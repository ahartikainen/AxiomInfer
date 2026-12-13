"""Share successful read-only checks within one evidence traversal.

No persistent cache: a top-level call always re-reads the source, ledgers and
archives. Nested checks share results only until that call returns or raises.
Do not wrap compilation/audit runs or mutation operations in a session. In
particular the final source check after Lean execution starts a fresh session.
Archive validation itself is never memoized: each supplied ZIP is checked.
"""
from __future__ import annotations

from contextlib import contextmanager
from contextvars import ContextVar
from copy import deepcopy
from functools import wraps
from pathlib import Path

_active = ContextVar('evidence_validation_session', default=None)


@contextmanager
def validation_session():
    current = _active.get()
    if current is not None:
        yield current
        return
    current = {}
    token = _active.set(current)
    try:
        yield current
    finally:
        _active.reset(token)


def validation_scope(fn):
    """Share nested check results during an archive or registry traversal."""
    @wraps(fn)
    def wrapped(*args, **kwargs):
        with validation_session():
            return fn(*args, **kwargs)
    return wrapped


def cached_check(fn):
    """Cache a successful check(root), not failed checks or archive inputs."""
    @wraps(fn)
    def wrapped(root=Path(__file__).resolve().parents[1]):
        key = (fn, Path(root).resolve())
        with validation_session() as cache:
            if key not in cache:
                # Store only after success, and isolate callers from mutation.
                cache[key] = deepcopy(fn(root))
            return deepcopy(cache[key])
    return wrapped
