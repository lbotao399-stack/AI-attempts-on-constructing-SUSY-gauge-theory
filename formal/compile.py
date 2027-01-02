#!/usr/bin/env python3
"""Compact compiler diagnostics for check.sh and one.sh. Never writes a receipt."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def run(args, env, *, timeout=None, limit=None):
    """Preserve the compiler's status, even if no line matched the filter."""
    with tempfile.TemporaryFile() as log:
        try:
            status = subprocess.run(args, env=env, stdout=log, stderr=subprocess.STDOUT,
                                    timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            print(f"Lean timed out after {timeout} seconds", file=sys.stderr)
            status = 124
        log.seek(0)
        remaining = printed = 0
        for line in log:
            text = line.decode("utf-8", errors="replace")
            if text.startswith(("✔", "⚠", "ℹ", "warning")):
                remaining = 0
            if any(m in text for m in ("PANIC", "declaration uses `sorry`", "uncaught exception")):
                status = status or 1
                remaining = 12
            if text.startswith(("error", "info:")) or ": error" in text or "axioms" in text:
                remaining = 26 if limit else 12
            if remaining or "Build completed" in text:
                if limit is None or printed < limit:
                    print(text.rstrip()[:420])
                    printed += 1
                remaining = max(0, remaining - 1)
        if status:
            if not printed:
                log.seek(max(0, log.seek(0, os.SEEK_END) - 2000))
                print(log.read().decode("utf-8", errors="replace"), file=sys.stderr)
            sys.exit(status if status > 0 else 128 - status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["build", "one"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    root = args.directory.resolve()
    env = dict(os.environ, ELAN_HOME=str(root / "elan"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"), LEAN_ABORT_ON_PANIC="1")
    os.chdir(root / "project")
    if args.mode == "build":
        run(["lake", "build", *args.modules], env)
        return
    if len(args.modules) != 1 or "/" in args.modules[0] or "" in args.modules[0].split("."):
        parser.error("one.sh expects a single dotted module name")
    src = Path(*args.modules[0].split(".")).with_suffix(".lean")
    if not src.is_file():
        parser.error(f"missing source: {src}")
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True, env=env).strip()
    dst = Path(".lake/build/lib/lean") / src.with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dst.parent) as folder:
        out = Path(folder) / dst.name
        run(["lean", "-o", out, src], env, timeout=float(env.get("T", "110")),
            limit=int(env.get("H", "90")))
        if not out.is_file() or out.stat().st_size == 0:
            sys.exit(f"Lean produced no object for {src}")
        for sidecar in out.parent.glob(out.name + ".*"):
            sidecar.replace(dst.parent / sidecar.name)
        out.replace(dst)
    print(dst)


if __name__ == "__main__":
    main()
