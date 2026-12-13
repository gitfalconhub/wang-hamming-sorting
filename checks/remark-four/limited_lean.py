"""Run a single Lean worker with a shared 90%-of-one-core budget on POSIX."""
import fcntl
import hashlib
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

WINDOW = 0.1
# A small timing margin keeps the long-run duty cycle below the requested ceiling.
RUN = 0.089
KEY = hashlib.sha256(os.fsencode(Path(__file__).resolve().parent)).hexdigest()[:20]


def run(command, **kwargs):
    lock = Path(tempfile.gettempdir()) / f"wang-lean-{os.getuid()}-{KEY}.lock"
    with lock.open("a") as guard:
        fcntl.flock(guard, fcntl.LOCK_EX)
        with subprocess.Popen(command, **kwargs) as child:
            def forward(signum, _frame):
                if child.poll() is None:
                    child.send_signal(signal.SIGCONT)
                    child.send_signal(signum)

            old = {s: signal.signal(s, forward) for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)}
            try:
                while child.poll() is None:
                    start = time.monotonic()
                    child.send_signal(signal.SIGCONT)
                    time.sleep(RUN)
                    if child.poll() is not None:
                        break
                    child.send_signal(signal.SIGSTOP)
                    # Charge any late wake-up to the next idle interval.
                    active = time.monotonic() - start
                    time.sleep(max(WINDOW - active, active / 9))
                return child.returncode
            finally:
                if child.poll() is None:
                    child.send_signal(signal.SIGCONT)
                    child.terminate()
                for sig, handler in old.items():
                    signal.signal(sig, handler)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: limited_lean.py LEAN [OPTIONS]")
    raise SystemExit(run(sys.argv[1:]))
