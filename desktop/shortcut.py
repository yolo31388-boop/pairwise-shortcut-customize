"""自定义快捷键子系统。

设计要点（与六个需求一一对应）：

* 绑定按注销重注册 —— :func:`sct_rebind` 先解除动作的旧组合键，再注册新组合键，
  注册失败时不会留下半完成状态。
* 冲突按优先级裁决 —— 同一个组合键被多个动作占用时，:func:`sct_conflict_priority`
  按 ``priority`` 选出唯一生效的动作；同优先级时以最后注册者为准（结果可复现）。
* 输入态按焦点屏蔽 —— :func:`sct_focus_mute` 在输入框/可编辑区域获得焦点时，
  屏蔽纯字符类（无 ctrl/alt/meta 修饰）的全局快捷键，避免吃掉用户输入。
* 配置按持久化 —— :func:`sct_persist` / :func:`load_shortcut` 以版本化 JSON 原子
  写入磁盘，重启后恢复；文件损坏时回退到默认配置而不是静默崩溃。
* 重复按显式提示 —— :func:`sct_duplicate_hint` 与 :func:`sct_rebind` 在组合键
  已被其他动作占用时返回可展示的提示，默认拒绝静默覆盖。
* 生效按全局广播 —— 注册表变更后 :func:`sct_broadcast` 通知所有订阅者，
  监听器异常被收集而不是中断广播。

所有对外函数都做了输入宽松处理：无法识别的参数会被忽略（而不是抛出异常），
并返回结构化的、可 JSON 序列化的结果，便于 UI 层直接展示。
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
from pathlib import Path

# ---------------------------------------------------------------------------
# 常量
# ---------------------------------------------------------------------------

PRIORITY_SYSTEM = 100      # 系统级（不可被用户动作抢占）
PRIORITY_APP = 50          # 应用内置动作（例如保存）
PRIORITY_USER = 10         # 用户自定义动作

MODIFIERS = ("ctrl", "alt", "shift", "meta")

_MODIFIER_ALIASES = {
    "control": "ctrl",
    "ctl": "ctrl",
    "cmd": "meta",
    "command": "meta",
    "super": "meta",
    "win": "meta",
    "windows": "meta",
    "option": "alt",
    "opt": "alt",
}

_KEY_ALIASES = {
    "esc": "escape",
    "del": "delete",
    "return": "enter",
    "ins": "insert",
}

_NAMED_KEYS = {
    "escape", "enter", "tab", "space", "backspace", "delete", "insert",
    "up", "down", "left", "right", "home", "end", "pageup", "pagedown",
} | {f"f{i}" for i in range(1, 25)}

_EDITABLE_TAGS = {
    "input", "text", "textarea", "search", "editable", "contenteditable",
    "textbox", "textfield", "combobox", "richtext", "richtextbox",
}

#: 内置动作及其默认组合键。应用动作优先级高于用户动作，
#: 所以 ``Ctrl+S`` 与自定义动作冲突时会由保存动作胜出。
DEFAULT_BINDINGS = [
    {"action": "save", "combo": "ctrl+s", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
    {"action": "copy", "combo": "ctrl+c", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
    {"action": "paste", "combo": "ctrl+v", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
    {"action": "undo", "combo": "ctrl+z", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
    {"action": "redo", "combo": "ctrl+shift+z", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
    {"action": "find", "combo": "ctrl+f", "priority": PRIORITY_APP, "scope": "app", "source": "builtin"},
]

CONFIG_VERSION = 1

#: 进程级订阅者（供不持有注册表对象的 UI 层使用）。
_GLOBAL_LISTENERS: list = []


# ---------------------------------------------------------------------------
# 组合键规范化
# ---------------------------------------------------------------------------

def normalize_combo(combo) -> str:
    """把 ``"Ctrl + S"``、``"cmd+shift+z"`` 等写法规范成 ``"ctrl+s"``。

    无法识别时抛出 :class:`ValueError`，调用方（各 sct_* 函数）会捕获它。
    """
    if isinstance(combo, dict):
        combo = combo.get("combo")
    if not isinstance(combo, str):
        raise ValueError(f"组合键必须是字符串，收到 {type(combo).__name__}")

    text = re.sub(r"\s*\+\s*", "+", combo.strip().lower())
    if not text:
        raise ValueError("组合键为空")

    parts = text.split("+")
    if any(not p for p in parts):
        raise ValueError(f"组合键格式非法: {combo!r}")

    mods: list[str] = []
    key = None
    for part in parts:
        part = _MODIFIER_ALIASES.get(part, part)
        if part in MODIFIERS:
            if part not in mods:
                mods.append(part)
        else:
            if key is not None:
                raise ValueError(f"组合键包含多个主键: {combo!r}")
            key = _KEY_ALIASES.get(part, part)

    if key is None:
        raise ValueError(f"组合键缺少主键: {combo!r}")

    if len(key) != 1 and key not in _NAMED_KEYS:
        raise ValueError(f"无法识别的主键 {key!r}（{combo!r}）")

    ordered = [m for m in MODIFIERS if m in mods]
    return "+".join(ordered + [key])


def try_normalize_combo(value):
    """规范化组合键，失败返回 ``None``（用于宽松解析参数）。"""
    try:
        return normalize_combo(value)
    except (ValueError, TypeError):
        return None


def is_plain_typing(combo) -> bool:
    """是否为纯字符输入类组合键（没有 ctrl/alt/meta 修饰）。"""
    canonical = try_normalize_combo(combo)
    if canonical is None:
        return False
    parts = canonical.split("+")
    return not any(p in ("ctrl", "alt", "meta") for p in parts[:-1])


# ---------------------------------------------------------------------------
# 注册表
# ---------------------------------------------------------------------------

def _coerce_priority(value, default: int = PRIORITY_USER) -> int:
    try:
        return int(value)
    except (TypeError, ValueError):
        return default


def _normalize_binding(entry) -> dict | None:
    """把各种输入形态的绑定统一成内部结构。"""
    if isinstance(entry, dict):
        action = entry.get("action")
        combo = entry.get("combo")
        extra = dict(entry)
    elif isinstance(entry, (list, tuple)) and len(entry) >= 2:
        action, combo = entry[0], entry[1]
        extra = {"priority": entry[2]} if len(entry) > 2 else {}
    elif isinstance(entry, str) and ":" in entry:
        action, combo = entry.split(":", 1)
        extra = {}
    else:
        return None

    if not isinstance(action, str) or not action.strip():
        return None
    canonical = try_normalize_combo(combo)
    if canonical is None:
        return None

    return {
        "action": action.strip(),
        "combo": canonical,
        "priority": _coerce_priority(extra.get("priority"), PRIORITY_USER),
        "scope": extra.get("scope") or "user",
        "enabled": bool(extra.get("enabled", True)),
        "source": extra.get("source") or "user",
        "allow_in_input": bool(
            extra.get("allow_in_input", extra.get("mute_in_input") is False)
        ),
        "mute_in_input": bool(extra.get("mute_in_input", False)),
    }


class ShortcutRegistry:
    """快捷键注册表。

    同时支持像 ``dict`` 一样按动作名读取组合键（``registry["save"]``），
    便于 UI 层与测试直接消费。
    """

    def __init__(self, bindings=None, listeners=None, name: str = "default"):
        self.name = name
        self.bindings: list[dict] = []
        self.listeners: list = list(listeners or [])
        self.audit: list[dict] = []
        self.fallback_used = False
        self._seq = 0
        if bindings:
            self.load_bindings(bindings, replace=True, audit=False)

    # -- 构造 ---------------------------------------------------------------
    @classmethod
    def from_defaults(cls, **kwargs) -> "ShortcutRegistry":
        return cls(DEFAULT_BINDINGS, **kwargs)

    def copy(self) -> "ShortcutRegistry":
        clone = ShortcutRegistry()
        clone.name = self.name
        clone._seq = self._seq
        clone.bindings = [dict(b) for b in self.bindings]
        clone.listeners = list(self.listeners)
        clone.audit = [dict(a) for a in self.audit]
        clone.fallback_used = self.fallback_used
        return clone

    def load_bindings(self, entries, replace: bool = True, audit: bool = True):
        if replace:
            self.bindings = []
        added = []
        for entry in entries or []:
            normalized = _normalize_binding(entry)
            if normalized is None:
                if audit:
                    self._audit("invalid-binding", entry=str(entry))
                continue
            self._seq += 1
            normalized["seq"] = self._seq
            self.bindings.append(normalized)
            added.append(normalized)
        if audit:
            self._audit("load", count=len(added))
        return added

    # -- dict 风格访问 -------------------------------------------------------
    def __getitem__(self, action):
        binding = self.find(action)
        if binding is None:
            raise KeyError(action)
        return binding["combo"]

    def __contains__(self, action) -> bool:
        return self.find(action) is not None

    def __iter__(self):
        return iter(self.actions())

    def __len__(self) -> int:
        return len(self.bindings)

    def __eq__(self, other) -> bool:
        if isinstance(other, ShortcutRegistry):
            return self.to_dict() == other.to_dict()
        if isinstance(other, dict):
            return self.as_mapping() == other
        return NotImplemented

    def __repr__(self) -> str:
        return f"ShortcutRegistry(actions={len(self.actions())}, bindings={len(self.bindings)})"

    def keys(self):
        return self.as_mapping().keys()

    def items(self):
        return self.as_mapping().items()

    def as_mapping(self) -> dict:
        """动作名 -> 当前生效组合键（冲突时只保留胜者）。"""
        mapping = {}
        for binding in self.active_bindings():
            mapping[binding["action"]] = binding["combo"]
        return mapping

    # -- 查询 ---------------------------------------------------------------
    def actions(self) -> list[str]:
        return [b["action"] for b in self.bindings]

    def find(self, action, enabled_only: bool = True):
        """返回动作当前生效的绑定（冲突时按优先级选胜者）。"""
        candidates = [
            b for b in self.bindings
            if b["action"] == action and (b["enabled"] or not enabled_only)
        ]
        if not candidates:
            return None
        return max(candidates, key=_rank)

    def bindings_for_combo(self, combo) -> list[dict]:
        canonical = try_normalize_combo(combo)
        if canonical is None:
            return []
        return [b for b in self.bindings if b["combo"] == canonical and b["enabled"]]

    def conflicts(self) -> list[dict]:
        grouped: dict[str, list[dict]] = {}
        for binding in self.bindings:
            if binding["enabled"]:
                grouped.setdefault(binding["combo"], []).append(binding)

        result = []
        for combo, candidates in grouped.items():
            distinct = {b["action"] for b in candidates}
            if len(distinct) < 2:
                continue
            winner = max(candidates, key=_rank)
            losers = [b for b in candidates if b is not winner]
            result.append({
                "combo": combo,
                "winner": winner["action"],
                "winner_binding": _public(winner),
                "losers": [_public(b) for b in losers],
                "reason": "priority",
                "tie": len({b["priority"] for b in candidates}) == 1,
            })
        return result

    def resolve(self, combo):
        canonical = try_normalize_combo(combo)
        if canonical is None:
            return None
        candidates = self.bindings_for_combo(canonical)
        if not candidates:
            return None
        return max(candidates, key=_rank)

    def active_bindings(self) -> list[dict]:
        grouped: dict[str, list[dict]] = {}
        for binding in self.bindings:
            if binding["enabled"]:
                grouped.setdefault(binding["combo"], []).append(binding)
        return [max(candidates, key=_rank) for candidates in grouped.values()]

    # -- 变更 ---------------------------------------------------------------
    def unbind(self, action=None, combo=None) -> list[dict]:
        """注销绑定；``action`` 与 ``combo`` 至少给出一个。"""
        canonical = try_normalize_combo(combo) if combo is not None else None
        removed = []
        kept = []
        for binding in self.bindings:
            match_action = action is not None and binding["action"] == action
            match_combo = canonical is not None and binding["combo"] == canonical
            if match_action or match_combo:
                removed.append(binding)
            else:
                kept.append(binding)
        if removed:
            self.bindings = kept
            self._audit("unbind", action=action, combo=canonical, removed=len(removed))
        return [_public(b) for b in removed]

    def register(self, binding) -> dict | None:
        normalized = _normalize_binding(binding)
        if normalized is None:
            return None
        self._seq += 1
        normalized["seq"] = self._seq
        self.bindings.append(normalized)
        self._audit("bind", action=normalized["action"], combo=normalized["combo"])
        return _public(normalized)

    def notify(self, event=None, listeners=None) -> dict:
        """把变更广播给所有订阅者；单个监听器出错不影响其余监听器。"""
        event = dict(event or {})
        event.setdefault("type", "shortcut:changed")
        event.setdefault("registry", self.name)
        event.setdefault("bindings", [b["combo"] + " -> " + b["action"] for b in self.active_bindings()])

        targets = list(listeners or []) + list(self.listeners) + list(_GLOBAL_LISTENERS)
        errors = []
        delivered = 0
        for listener in targets:
            if not callable(listener):
                errors.append({"listener": repr(listener), "error": "not callable"})
                continue
            try:
                listener(dict(event))
                delivered += 1
            except Exception as exc:  # pragma: no cover - 防御性
                errors.append({"listener": getattr(listener, "__name__", repr(listener)), "error": str(exc)})
        self._audit("broadcast", delivered=delivered, failed=len(errors))
        return {"delivered": delivered, "failed": len(errors), "errors": errors, "event": event}

    def subscribe(self, listener) -> bool:
        if not callable(listener):
            return False
        if listener not in self.listeners:
            self.listeners.append(listener)
        return True

    def unsubscribe(self, listener) -> bool:
        if listener in self.listeners:
            self.listeners.remove(listener)
            return True
        return False

    # -- 序列化 -------------------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "version": CONFIG_VERSION,
            "name": self.name,
            "bindings": [_public(b) for b in self.bindings],
        }

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), ensure_ascii=False, indent=indent, sort_keys=True)

    def _audit(self, op: str, **detail):
        self.audit.append({"op": op, **detail})


def _rank(binding: dict) -> tuple[int, int]:
    """裁决顺序：优先级高者胜；同优先级时后注册者胜。"""
    return (binding["priority"], binding.get("seq", 0))


def _public(binding: dict) -> dict:
    return dict(binding)


# ---------------------------------------------------------------------------
# 宽松参数解析
# ---------------------------------------------------------------------------

def _coerce_registry(value, *, defaults: bool = False) -> ShortcutRegistry:
    """把任意输入转换为注册表；无法识别时返回空注册表（或默认注册表）。"""
    if isinstance(value, ShortcutRegistry):
        return value
    if isinstance(value, dict):
        if isinstance(value.get("bindings"), (list, tuple)):
            registry = ShortcutRegistry(name=str(value.get("name", "loaded")))
            registry.load_bindings(value["bindings"], replace=True, audit=False)
            return registry
        # 也接受 {"save": "ctrl+s", ...} 这种简化写法
        mapping = [
            {"action": k, "combo": v}
            for k, v in value.items()
            if isinstance(k, str) and isinstance(v, str) and try_normalize_combo(v)
        ]
        if mapping:
            registry = ShortcutRegistry(name="loaded")
            registry.load_bindings(mapping, replace=True, audit=False)
            return registry
        return ShortcutRegistry.from_defaults() if defaults else ShortcutRegistry()
    if isinstance(value, (list, tuple)):
        registry = ShortcutRegistry(name="loaded")
        registry.load_bindings(value, replace=True, audit=False)
        return registry
    if isinstance(value, (str, os.PathLike)):
        # 注册表也可能是配置文件路径
        try:
            loaded = _read_registry_file(Path(value))
        except (OSError, ValueError):
            loaded = None
        if loaded is not None:
            return loaded
    return ShortcutRegistry.from_defaults() if defaults else ShortcutRegistry()


def _split_rebind_args(args, kwargs):
    registry = None
    action = None
    combo = None
    for arg in args:
        if registry is None and isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            continue
        canonical = try_normalize_combo(arg) if isinstance(arg, str) else None
        if canonical is not None and combo is None:
            combo = canonical
        elif isinstance(arg, str) and action is None:
            action = arg.strip()
        elif isinstance(arg, (int, float)) and registry is None:
            registry = arg  # 交给 _coerce_registry 处理（通常得到空表）
    action = kwargs.get("action", action)
    combo = kwargs.get("combo", combo)
    registry = kwargs.get("registry", registry)
    return _coerce_registry(registry), action, combo


# ---------------------------------------------------------------------------
# 需求 1 / 5：注销重注册 + 重复提示
# ---------------------------------------------------------------------------

def sct_rebind(*args, **kwargs) -> dict:
    """把 ``action`` 重新绑定到 ``combo``：先注销旧绑定，再注册新绑定。

    重复占用默认 **拒绝** 并返回显式提示（不会静默覆盖），
    只有传入 ``force=True`` / ``on_duplicate="allow"`` 才会同时保留冲突绑定
    （之后仍由优先级裁决），``on_duplicate="replace"`` 则会显式替换旧动作。
    """
    registry, action, combo = _split_rebind_args(args, kwargs)
    force = bool(kwargs.get("force", False))
    on_duplicate = kwargs.get("on_duplicate", "allow" if force else "reject")
    now_priority = kwargs.get("priority")

    if action is None and combo is None:
        return {
            "ok": False,
            "status": "noop",
            "message": "未提供动作或组合键，未做任何变更",
            "action": None,
            "combo": None,
            "registered": False,
            "released": [],
            "duplicate": False,
        }

    if action is not None and not isinstance(action, str):
        action = str(action)
    if combo is not None:
        combo = try_normalize_combo(combo)
        if combo is None:
            return _rebind_error(action, kwargs.get("combo", combo), "组合键格式非法")
    if action is not None:
        action = action.strip()
        if not action:
            return _rebind_error(action, combo, "动作名不能为空")

    # 只给组合键：注销该组合键上的所有绑定。
    if action is None:
        removed = registry.unbind(combo=combo)
        result = registry.notify({"type": "shortcut:unbound", "combo": combo})
        return {
            "ok": True,
            "status": "unbound",
            "message": f"已注销组合键 {combo} 上的 {len(removed)} 个绑定",
            "action": None,
            "combo": combo,
            "registered": False,
            "released": [r["combo"] for r in removed],
            "removed": removed,
            "duplicate": False,
            "broadcast": result["delivered"],
        }

    # 只给动作：解除该动作的绑定。
    if combo is None:
        removed = registry.unbind(action=action)
        registry.notify({"type": "shortcut:unbound", "action": action})
        return {
            "ok": True,
            "status": "unbound" if removed else "noop",
            "message": (f"已解除动作 {action} 的 {len(removed)} 个绑定"
                        if removed else f"动作 {action} 没有已注册的绑定"),
            "action": action,
            "combo": None,
            "registered": False,
            "released": [r["combo"] for r in removed],
            "removed": removed,
            "duplicate": False,
        }

    # 重复检测：新组合键已被其他动作占用时，给出显式提示。
    existing = [b for b in registry.bindings_for_combo(combo) if b["action"] != action]
    if existing and on_duplicate == "reject":
        hint = sct_duplicate_hint(registry, action=action, combo=combo)
        return {
            "ok": False,
            "status": "rejected",
            "message": hint["message"],
            "action": action,
            "combo": combo,
            "registered": False,
            "released": [],
            "duplicate": True,
            "conflict_with": hint["conflict_with"],
            "hint": hint,
        }

    old_bindings = [b for b in registry.bindings if b["action"] == action]
    old_combos = [b["combo"] for b in old_bindings]
    if on_duplicate == "replace" and existing:
        registry.unbind(combo=combo)

    if now_priority is not None:
        priority = _coerce_priority(now_priority)
    elif old_bindings:
        priority = old_bindings[0]["priority"]
    else:
        priority = PRIORITY_USER

    # 先注销旧绑定，再注册新绑定（不会残留旧组合键）。
    registry.unbind(action=action)
    binding = registry.register({
        "action": action,
        "combo": combo,
        "priority": priority,
        "scope": kwargs.get("scope", "user"),
        "source": kwargs.get("source", "user"),
    })
    if binding is None:
        return _rebind_error(action, combo, "绑定注册失败")

    event = {
        "type": "shortcut:rebound",
        "action": action,
        "combo": combo,
        "previous_combo": old_combos[0] if old_combos else None,
    }
    broadcast = registry.notify(event)

    return {
        "ok": True,
        "status": "rebound",
        "message": f"动作 {action} 已从 {old_combos[0] if old_combos else '（无）'} 改绑到 {combo}",
        "action": action,
        "combo": combo,
        "previous_combo": old_combos[0] if old_combos else None,
        "registered": True,
        "released": old_combos,
        "duplicate": bool(existing),
        "conflict_with": [b["action"] for b in registry.bindings_for_combo(combo) if b["action"] != action],
        "priority": priority,
        "broadcast": broadcast["delivered"],
    }


def _rebind_error(action, combo, message) -> dict:
    return {
        "ok": False,
        "status": "error",
        "message": message,
        "action": action,
        "combo": combo,
        "registered": False,
        "released": [],
        "duplicate": False,
    }


def sct_duplicate_hint(*args, **kwargs) -> dict:
    """检测组合键重复占用，返回可直接展示给用户的提示。

    没有冲突时 ``duplicate`` 为 ``False``，``message`` 为空字符串。
    """
    registry = None
    action = None
    combo = None
    for arg in args:
        if registry is None and isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
        elif isinstance(arg, str):
            canonical = try_normalize_combo(arg)
            if canonical is not None and combo is None:
                combo = canonical
            elif action is None:
                action = arg
    registry = _coerce_registry(kwargs.get("registry", registry))
    action = kwargs.get("action", action)
    combo = kwargs.get("combo", combo)
    if combo is not None:
        combo = try_normalize_combo(combo)

    if combo is not None:
        occupied = [b for b in registry.bindings_for_combo(combo) if b["action"] != action]
        duplicate = bool(occupied)
        hist = [b["action"] for b in occupied]
        if duplicate:
            message = (
                f"快捷键 {combo} 已被动作 {'、'.join(hist)} 占用；"
                f"为避免静默覆盖，本次绑定未生效。请改选其他组合键，"
                f"或显式选择替换/保留冲突。"
            )
        else:
            message = ""
        return {
            "duplicate": duplicate,
            "combo": combo,
            "action": action,
            "conflict_with": hist,
            "occupied": [_public(b) for b in occupied],
            "message": message,
            "hint": message,
        }

    # 未指定组合键：汇总整张表的冲突。
    conflicts = registry.conflicts()
    message = ""
    if conflicts:
        message = "；".join(
            f"{c['combo']} 被 {'、'.join([c['winner']] + [b['action'] for b in c['losers']])} 占用，"
            f"当前生效动作：{c['winner']}"
            for c in conflicts
        )
    return {
        "duplicate": bool(conflicts),
        "combo": None,
        "action": action,
        "conflict_with": [c["winner"] for c in conflicts],
        "conflicts": conflicts,
        "message": message,
        "hint": message,
    }


# ---------------------------------------------------------------------------
# 需求 2：冲突按优先级裁决
# ---------------------------------------------------------------------------

def sct_conflict_priority(*args, **kwargs) -> dict:
    """对同一组合键上的多个动作按优先级裁决出唯一生效动作。

    ``priority`` 越大越优先；同优先级时后注册者胜。
    """
    registry = None
    combos = []
    for arg in args:
        if registry is None and isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            continue
        canonical = try_normalize_combo(arg) if isinstance(arg, str) else None
        if canonical is not None:
            combos.append(canonical)
        elif isinstance(arg, (int, float)) and registry is None:
            registry = arg

    registry = _coerce_registry(kwargs.get("registry", registry))
    kw_combo = kwargs.get("combo")
    if kw_combo:
        canonical = try_normalize_combo(kw_combo)
        if canonical:
            combos.append(canonical)

    if combos:
        reports = []
        for combo in dict.fromkeys(combos):
            candidates = registry.bindings_for_combo(combo)
            if not candidates:
                reports.append({
                    "combo": combo,
                    "winner": None,
                    "winner_binding": None,
                    "losers": [],
                    "reason": "unbound",
                    "resolved": False,
                })
                continue
            winner = max(candidates, key=_rank)
            losers = [b for b in candidates if b is not winner]
            reports.append({
                "combo": combo,
                "winner": winner["action"],
                "winner_binding": _public(winner),
                "losers": [_public(b) for b in losers],
                "reason": "priority" if losers else "single",
                "resolved": True,
                "tie": len({b["priority"] for b in candidates}) == 1,
            })
        first = reports[0]
        return {
            "policy": "priority",
            "conflicts": reports,
            "count": sum(1 for r in reports if r["losers"]),
            "resolved": sum(1 for r in reports if r["resolved"]),
            "winner": first["winner"],
            "combo": first["combo"],
            "losers": first["losers"],
            "reason": first["reason"],
        }

    conflicts = registry.conflicts()
    return {
        "policy": "priority",
        "conflicts": conflicts,
        "count": len(conflicts),
        "resolved": len(conflicts),
        "winner": conflicts[0]["winner"] if conflicts else None,
        "combo": conflicts[0]["combo"] if conflicts else None,
        "losers": conflicts[0]["losers"] if conflicts else [],
        "reason": "priority" if conflicts else "none",
    }


# ---------------------------------------------------------------------------
# 需求 3：输入态按焦点屏蔽
# ---------------------------------------------------------------------------

def _is_editable_focus(focus) -> bool:
    if focus is None or focus is False:
        return False
    if focus is True:
        return True
    if isinstance(focus, str):
        token = focus.strip().lower()
        return token in _EDITABLE_TAGS or token in {"true", "editing", "focused", "input"}
    if isinstance(focus, (int, float)):
        return False
    if isinstance(focus, dict):
        if focus.get("editable") or focus.get("is_input"):
            return True
        for key in ("type", "tag", "tagName", "role", "widget"):
            value = focus.get(key)
            if isinstance(value, str) and value.strip().lower() in _EDITABLE_TAGS:
                return True
        # 只有明确 focused=True 且带输入语义时才静音，避免误判。
        for key in ("focus", "focused", "active"):
            value = focus.get(key)
            if isinstance(value, str) and value.strip().lower() in _EDITABLE_TAGS:
                return True
        return False
    return False


def sct_focus_mute(*args, **kwargs) -> dict:
    """根据焦点状态决定是否屏蔽快捷键。

    规则：输入框/可编辑区域获得焦点时，纯字符类快捷键（无 ctrl/alt/meta）
    一律屏蔽；带修饰键的快捷键默认放行，除非绑定显式声明 ``mute_in_input``。
    """
    focus = None
    combo = None
    registry = None
    for arg in args:
        if focus is None and isinstance(arg, (bool, dict)):
            focus = arg
        elif focus is None and isinstance(arg, str) and _is_editable_focus(arg):
            focus = arg
        elif isinstance(arg, (ShortcutRegistry, list, tuple)):
            registry = arg
        elif isinstance(arg, str) and registry is None and try_normalize_combo(arg) is not None:
            combo = try_normalize_combo(arg)
        elif focus is None and isinstance(arg, str):
            focus = arg
    if kwargs.get("focus") is not None:
        focus = kwargs["focus"]
    if kwargs.get("combo") is not None and try_normalize_combo(kwargs["combo"]):
        combo = try_normalize_combo(kwargs["combo"])
    registry = _coerce_registry(kwargs.get("registry", registry))

    editable = _is_editable_focus(focus)
    binding = registry.find(kwargs.get("action")) if kwargs.get("action") else None
    if binding is None and combo is not None:
        binding = registry.resolve(combo) or {}
    binding = binding or {}

    if binding.get("mute_in_input"):
        muted = bool(editable)
        reason = "binding-muted-in-input" if muted else None
    elif editable and is_plain_typing(combo or binding.get("combo")):
        muted = True
        reason = "text-input-focus"
    elif editable and combo is None:
        muted = True
        reason = "text-input-focus"
    else:
        muted = False
        reason = None

    return {
        "focused": focus is not None and focus is not False,
        "editable": editable,
        "combo": combo or binding.get("combo"),
        "action": binding.get("action"),
        "muted": muted,
        "dispatch": not muted,
        "reason": reason,
        "message": (
            f"输入框聚焦中，已屏蔽快捷键 {combo or binding.get('combo')}"
            if muted and (combo or binding.get("combo"))
            else "输入框聚焦中，已屏蔽纯字符快捷键" if muted
            else ""
        ),
    }


# ---------------------------------------------------------------------------
# 需求 4：持久化
# ---------------------------------------------------------------------------

def default_config_path() -> Path:
    """默认配置位置：``$PAIRWISE_SHORTCUT_CONFIG`` 或用户配置目录。"""
    env = os.environ.get("PAIRWISE_SHORTCUT_CONFIG")
    if env:
        return Path(env).expanduser()
    base = os.environ.get("XDG_CONFIG_HOME")
    if base:
        return Path(base) / "pairwise-shortcut" / "shortcuts.json"
    return Path.home() / ".config" / "pairwise-shortcut" / "shortcuts.json"


def _read_registry_file(path: Path) -> ShortcutRegistry | None:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("bindings"), (list, tuple)):
        raise ValueError(f"配置格式非法: {path}")
    registry = ShortcutRegistry(name=str(data.get("name", "loaded")))
    registry.load_bindings(data["bindings"], replace=True, audit=False)
    return registry


def _looks_like_path(value) -> bool:
    if isinstance(value, os.PathLike):
        return True
    if isinstance(value, str):
        token = value.strip()
        return token.endswith(".json") or os.sep in token or (os.altsep and os.altsep in token)
    return False


def _atomic_write_text(path: Path, text: str):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix=".shortcut-", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp, path)
    except Exception:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def sct_persist(*args, **kwargs) -> dict:
    """把注册表持久化为 JSON；给出路径时原子写入磁盘。

    未给路径时只在内存中生成序列化结果（``saved=False``），方便预检与测试。
    """
    registry = None
    path = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
        elif _looks_like_path(arg):
            path = arg
        elif isinstance(arg, (int, float)) and registry is None:
            registry = arg
    if kwargs.get("registry") is not None:
        registry = kwargs["registry"]
    if kwargs.get("path") is not None:
        path = kwargs["path"]
    use_default = bool(kwargs.get("use_default_path", False))
    if path is None and use_default:
        path = default_config_path()

    registry = _coerce_registry(registry)
    data = registry.to_dict()
    text = json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"

    saved = False
    error = None
    if path is not None:
        try:
            _atomic_write_text(Path(path), text)
            saved = True
            registry._audit("persist", path=str(path), count=len(registry.bindings))
        except OSError as exc:
            error = str(exc)

    return {
        "ok": saved or path is None,
        "saved": saved,
        "path": str(path) if path is not None else None,
        "count": len(registry.bindings),
        "version": CONFIG_VERSION,
        "data": data,
        "text": text,
        "error": error,
    }


# ---------------------------------------------------------------------------
# 加载 / 构建 / 渲染
# ---------------------------------------------------------------------------

def load_shortcut(*args, **kwargs) -> ShortcutRegistry:
    """从文件、字典或列表加载注册表。

    未给来源时读取默认配置路径；文件缺失或损坏时回退到默认快捷键，
    并记录 ``fallback_used``，对应“重启不能回到错误默认”的场景。
    """
    source = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            source = arg
            break
        if isinstance(arg, (str, os.PathLike)) and _looks_like_path(arg):
            source = arg
            break
    if kwargs.get("source") is not None:
        source = kwargs["source"]

    if source is None:
        default_path = default_config_path()
        if default_path.exists():
            source = default_path
        else:
            # 首次运行没有配置文件：用默认快捷键，但不记为回退（没有出错）。
            registry = ShortcutRegistry.from_defaults(name="initial")
            registry._audit("load", reason="no-config-file", path=str(default_path))
            return registry

    if isinstance(source, ShortcutRegistry):
        return source
    if isinstance(source, (dict, list, tuple)):
        return _coerce_registry(source, defaults=True)
    if isinstance(source, (str, os.PathLike)):
        try:
            registry = _read_registry_file(Path(source))
            registry._audit("load", path=str(source), count=len(registry.bindings))
            return registry
        except (OSError, ValueError, json.JSONDecodeError) as exc:
            registry = ShortcutRegistry.from_defaults(name="fallback")
            registry.fallback_used = True
            registry._audit("fallback", path=str(source), reason=str(exc))
            return registry

    registry = ShortcutRegistry.from_defaults(name="fallback")
    registry.fallback_used = True
    registry._audit("fallback", reason=f"unrecognized source {source!r}")
    return registry


def build_shortcut(*args, **kwargs) -> ShortcutRegistry:
    """由内置默认 + 用户配置构建注册表；用户配置覆盖同名动作。"""
    config = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            config = arg
            break
    if kwargs.get("config") is not None:
        config = kwargs["config"]
    include_defaults = kwargs.get("defaults", True)

    if isinstance(config, ShortcutRegistry):
        registry = config.copy()
    else:
        registry = ShortcutRegistry.from_defaults(name="built")
        if isinstance(config, dict) and isinstance(config.get("bindings"), (list, tuple)):
            user_entries = config["bindings"]
        elif isinstance(config, (list, tuple)):
            user_entries = config
        elif isinstance(config, dict):
            user_entries = [
                {"action": k, "combo": v}
                for k, v in config.items()
                if isinstance(k, str) and isinstance(v, str) and try_normalize_combo(v)
            ]
        else:
            user_entries = []
        if not include_defaults:
            registry = ShortcutRegistry(name="built")
        for entry in user_entries:
            normalized = _normalize_binding(entry)
            if normalized is None:
                continue
            explicit_priority = isinstance(entry, dict) and "priority" in entry
            previous = registry.find(normalized["action"])
            # 用户覆盖同名动作时默认继承原优先级，避免内置保存等系统动作
            # 被用户级优先级意外削弱；只有显式给出 priority 才采用用户值。
            if not explicit_priority and previous is not None:
                normalized["priority"] = previous["priority"]
                if previous["scope"] == "app":
                    normalized["scope"] = "app"
            # 用户覆盖：先注销同名内置动作，再注册。
            registry.unbind(action=normalized["action"])
            normalized.setdefault("source", "user")
            registry.register(normalized)
        registry._audit("build", count=len(registry.bindings))
    return registry


def render_shortcut(*args, **kwargs) -> str:
    """把注册表渲染成可读文本，每行一个动作（冲突项标注优先级）。"""
    registry = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            break
    registry = _coerce_registry(kwargs.get("registry", registry))
    lines = []
    for binding in sorted(registry.active_bindings(), key=lambda b: (-b["priority"], b["action"])):
        flag = "" if binding["scope"] != "app" else " [app]"
        lines.append(f"{binding['combo']} -> {binding['action']} [priority={binding['priority']}]{flag}")
    conflicts = registry.conflicts()
    for conflict in conflicts:
        losers = ", ".join(b["action"] for b in conflict["losers"])
        lines.append(f"! {conflict['combo']}: {conflict['winner']} wins over {losers}")
    return "\n".join(lines) if lines else "(no bindings)"


def validate_shortcut(*args, **kwargs) -> dict:
    """校验注册表，返回 ``valid``、``errors`` 与 ``warnings``。"""
    registry = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            break
    registry = _coerce_registry(kwargs.get("registry", registry))

    errors = []
    warnings = []
    seen = {}
    for index, binding in enumerate(registry.bindings):
        if not binding.get("action"):
            errors.append({"index": index, "error": "missing action"})
        canonical = try_normalize_combo(binding.get("combo"))
        if canonical is None:
            errors.append({"index": index, "action": binding.get("action"), "error": "invalid combo"})
            continue
        if canonical != binding.get("combo"):
            errors.append({"index": index, "action": binding["action"],
                           "error": f"combo not normalized: {binding.get('combo')}"})
        key = (canonical, binding.get("scope", "user"))
        if binding.get("enabled", True) and key in seen:
            warnings.append({
                "combo": canonical,
                "actions": [seen[key], binding["action"]],
                "resolution": "priority",
            })
        seen.setdefault(key, binding["action"])
        if not isinstance(binding.get("priority"), int):
            errors.append({"index": index, "action": binding["action"], "error": "priority must be int"})

    return {
        "valid": not errors,
        "errors": errors,
        "warnings": warnings,
        "checked": len(registry.bindings),
    }


def metrics_shortcut(*args, **kwargs) -> dict:
    """统计注册表规模、冲突数、生效动作数等指标。"""
    registry = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            break
    registry = _coerce_registry(kwargs.get("registry", registry))
    conflicts = registry.conflicts()
    return {
        "bindings": len(registry.bindings),
        "actions": len({b["action"] for b in registry.bindings}),
        "active": len(registry.active_bindings()),
        "conflicts": len(conflicts),
        "duplicates": sum(len(c["losers"]) for c in conflicts),
        "disabled": sum(1 for b in registry.bindings if not b.get("enabled", True)),
        "broadcast_listeners": len(registry.listeners) + len(_GLOBAL_LISTENERS),
    }


def audit_shortcut(*args, **kwargs) -> dict:
    """返回注册表的操作审计日志。"""
    registry = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            registry = arg
            break
    registry = _coerce_registry(kwargs.get("registry", registry))
    return {
        "entries": [dict(entry) for entry in registry.audit],
        "count": len(registry.audit),
        "fallback_used": registry.fallback_used,
    }


def fallback_shortcut(*args, **kwargs) -> ShortcutRegistry:
    """构造回退注册表（内置默认），并标记 ``fallback_used=True``。"""
    registry = ShortcutRegistry.from_defaults(name="fallback")
    registry.fallback_used = True
    reason = kwargs.get("reason")
    if reason is None:
        for arg in args:
            if isinstance(arg, str) and not _looks_like_path(arg):
                reason = arg
                break
    registry._audit("fallback", reason=reason or "explicit fallback")
    return registry


# ---------------------------------------------------------------------------
# 需求 6：全局广播
# ---------------------------------------------------------------------------

def subscribe_listener(listener) -> bool:
    """订阅进程级快捷键变更事件。"""
    if not callable(listener):
        return False
    if listener not in _GLOBAL_LISTENERS:
        _GLOBAL_LISTENERS.append(listener)
    return True


def unsubscribe_listener(listener) -> bool:
    if listener in _GLOBAL_LISTENERS:
        _GLOBAL_LISTENERS.remove(listener)
        return True
    return False


def sct_broadcast(*args, **kwargs) -> dict:
    """把快捷键变更广播给注册表订阅者与进程级订阅者。

    单个监听器抛异常会被收集到 ``errors``，不影响其余监听器。
    """
    registry = None
    listeners = []
    event = None
    for arg in args:
        if isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            if isinstance(arg, (list, tuple)) and arg and all(callable(x) for x in arg):
                listeners.extend(arg)
            elif registry is None:
                registry = arg
            else:
                listeners.extend(arg)
        elif callable(arg):
            listeners.append(arg)
        elif isinstance(arg, dict) and registry is None:
            registry = arg
    if kwargs.get("registry") is not None:
        registry = kwargs["registry"]
    if kwargs.get("listeners"):
        value = kwargs["listeners"]
        listeners.extend([value] if callable(value) else list(value))
    if kwargs.get("event") is not None:
        event = kwargs["event"]

    registry = _coerce_registry(registry)
    event = dict(event or {})
    event.setdefault("type", "shortcut:changed")
    result = registry.notify(event, listeners=listeners)
    return result


# ---------------------------------------------------------------------------
# 确定性与回放
# ---------------------------------------------------------------------------

def determinism_shortcut(*args, **kwargs) -> dict:
    """重复执行同一构建/渲染流程，验证输出可复现。"""
    first = None
    second = None
    runs = []
    fn = None
    for arg in args:
        if callable(arg):
            fn = arg
        elif isinstance(arg, (ShortcutRegistry, dict, list, tuple)):
            first = arg
    if kwargs.get("fn") is not None:
        fn = kwargs["fn"]

    if fn is not None:
        try:
            first = fn()
            second = fn()
        except Exception as exc:  # pragma: no cover - 防御性
            return {"deterministic": False, "runs": 0, "digest": None, "error": str(exc)}
        runs.append(_stable_repr(first))
        runs.append(_stable_repr(second))
        deterministic = runs[0] == runs[1]
    else:
        registry = _coerce_registry(kwargs.get("registry", first))
        runs = [registry.to_json(), registry.to_json()]
        deterministic = runs[0] == runs[1]

    digest = hashlib.sha256(runs[0].encode("utf-8")).hexdigest()
    return {
        "deterministic": deterministic,
        "runs": len(runs),
        "digest": digest,
        "stable": runs[0] if runs else None,
    }


def _stable_repr(value) -> str:
    if isinstance(value, ShortcutRegistry):
        return value.to_json()
    if isinstance(value, dict):
        return json.dumps(value, ensure_ascii=False, sort_keys=True, default=str)
    try:
        return json.dumps(value, ensure_ascii=False, sort_keys=True, default=str)
    except TypeError:
        return repr(value)


def replay_shortcut(*args, **kwargs) -> dict:
    """按顺序回放事件流（rebind/unbind/broadcast），返回最终注册表。

    事件示例::

        {"type": "rebind", "action": "save", "combo": "ctrl+k"}
        {"type": "unbind", "action": "save"}
        {"type": "broadcast", "event": {"type": "shortcut:changed"}}
    """
    events = None
    registry = None
    for arg in args:
        if isinstance(arg, (list, tuple)) and not isinstance(arg, ShortcutRegistry):
            events = arg
        elif isinstance(arg, (ShortcutRegistry, dict)):
            registry = arg
    if kwargs.get("events") is not None:
        events = kwargs["events"]
    if kwargs.get("registry") is not None:
        registry = kwargs["registry"]
    registry = _coerce_registry(registry)
    events = list(events or [])

    applied = 0
    errors = []
    for index, event in enumerate(events):
        if not isinstance(event, dict):
            errors.append({"index": index, "error": "event must be a dict"})
            continue
        kind = event.get("type") or event.get("op")
        try:
            if kind in ("rebind", "bind", "set"):
                result = sct_rebind(
                    registry,
                    event.get("action"),
                    event.get("combo"),
                    priority=event.get("priority", PRIORITY_USER),
                    on_duplicate=event.get("on_duplicate", "allow"),
                )
                if not result.get("ok"):
                    errors.append({"index": index, "error": result.get("message")})
                else:
                    applied += 1
            elif kind in ("unbind", "remove"):
                registry.unbind(action=event.get("action"), combo=event.get("combo"))
                applied += 1
            elif kind == "broadcast":
                registry.notify(event.get("event"))
                applied += 1
            else:
                errors.append({"index": index, "error": f"unknown event type {kind!r}"})
        except Exception as exc:  # pragma: no cover - 防御性
            errors.append({"index": index, "error": str(exc)})

    return {
        "ok": not errors,
        "applied": applied,
        "errors": errors,
        "events": len(events),
        "registry": registry,
        "rendered": render_shortcut(registry),
    }
