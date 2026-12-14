"""Bounded subprocess replay with durable logs and live progress (no proof claims)."""
from __future__ import annotations

import os
import signal
import subprocess
import time
from pathlib import Path


def run_logged(argv, *, cwd, env, log: Path, timeout, label, heartbeat=30.0):
    """Return the child's exit code, or 124 after a wall-clock timeout.

    Use a real log file, not a pipe that could block a verbose child. Mirror
    newly written output to the Actions console and emit heartbeats even if
    the child has produced no bytes. Flush diagnostics from the child itself.
    """
    if timeout <= 0 or heartbeat <= 0:
        raise ValueError('process limits must be positive')
    started = time.monotonic()
    deadline = started + timeout
    print(f'START {label} timeout={timeout:.1f}s', flush=True)
    with log.open('wb', buffering=0) as writer, log.open('rb', buffering=0) as reader:
        child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=writer,
                                 stderr=subprocess.STDOUT,
                                 start_new_session=(os.name == 'posix'))

        def drain():
            while chunk := reader.read(65536):
                print(chunk.decode('utf-8', errors='replace'), end='', flush=True)

        def stop():
            if child.poll() is None:
                try:
                    if os.name == 'posix':
                        os.killpg(child.pid, signal.SIGKILL)
                    else:
                        child.kill()
                except ProcessLookupError:
                    pass
            child.wait()

        next_heartbeat = started + heartbeat
        rc = None
        try:
            while True:
                drain()
                rc = child.poll()
                if rc is not None:
                    break
                now = time.monotonic()
                if now >= deadline:
                    stop()
                    rc = 124
                    break
                if now >= next_heartbeat:
                    print(f'HEARTBEAT {label} elapsed={now-started:.1f}s '
                          f'limit={timeout:.1f}s log_bytes={reader.tell()}', flush=True)
                    next_heartbeat = now + heartbeat
                try:
                    child.wait(timeout=min(1.0, deadline-now, max(0.001, next_heartbeat-now)))
                except subprocess.TimeoutExpired:
                    pass
        finally:
            stop()
            drain()
    print(f'END {label} rc={rc} elapsed={time.monotonic()-started:.3f}s', flush=True)
    return rc
