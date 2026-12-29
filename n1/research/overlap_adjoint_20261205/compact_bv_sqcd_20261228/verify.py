"""Replay this directory with isolated Python processes. See README.md.

The two scripts imported from the parent are checked by their Git blob ID
before use. Source checks cover the local articles and their direct links.
No Git binary, web connection or checkout metadata is required.
"""
import argparse
from hashlib import sha1
from importlib.metadata import version
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent
PARENTS = {
    "check_overlap_breaking_rays_dec28.py": "4d7f6d2e1b2feccdbc43ff5eba09ed1d196d9621",
    "check_ward_mass_response.py": "76e412e4ec6a94d73991c38c30bc5e3df4dd72c0",
}
LINK = re.compile(r"\]\(([^ \n)]*?\.(?:md|py|lean|pdf)(?:#[^ \n)]*)?)\)")
HEADER = re.compile(r"^#+ +(.+)$", re.M)


def blob(path):
    raw = path.read_bytes()
    header = f"blob {len(raw)}\0".encode("ascii")
    return sha1(header+raw, usedforsecurity=False).hexdigest()


def anchors(target):
    text = target.read_text(encoding="utf-8")
    for heading in HEADER.findall(text):
        yield re.sub(r"[^\w -]", "", heading.strip().lower()).replace(" ", "-")
    yield from re.findall(r'<a (?:id|name)="([^"]+)"', text)


def references():
    """Yield all dependencies needed in a portable copy of these notes."""
    for name in PARENTS:
        yield ROOT.parent/name
    for f in sorted(ROOT.glob("*.md")):
        for link in LINK.findall(f.read_text(encoding="utf-8")):
            if not link.startswith(("http:", "https:")):
                yield (ROOT/unquote(link.split("#")[0])).resolve()


def validate():
    for name, pin in PARENTS.items():
        path = ROOT.parent/name
        if blob(path) != pin:
            raise ValueError(f"unexpected parent input: {name}, expected Git blob {pin}")
    errors = []
    linked = set()
    n = 0
    for f in sorted(ROOT.glob("*.md")):
        text = f.read_text(encoding="utf-8")
        if sum(line.strip() == "$$" for line in text.splitlines()) % 2:
            errors.append(f"{f.name}: unmatched display math delimiters")
        for link in LINK.findall(text):
            if link.startswith(("http:", "https:")):
                continue
            n += 1
            filename, _, slug = unquote(link).partition("#")
            target = ROOT/filename
            if not target.is_file():
                errors.append(f"{f.name}: missing {filename}")
            elif slug and target.suffix == ".md" and slug not in set(anchors(target)):
                errors.append(f"{f.name}: check heading {link}")
            linked.add(target.resolve())
    for f in sorted(ROOT.glob("*.md")):
        if f.name != "README.md" and f not in linked:
            errors.append(f"unlinked note: {f.name}")
    for f in sorted(ROOT.glob("*.py")):
        compile(f.read_bytes(), f.name, "exec")
    if errors:
        raise ValueError("\n".join(sorted(set(errors))))
    print(f"Checked {len(PARENTS)} imported files and {n} relative references.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source-only", action="store_true", help="validate links and imports only")
    cli.add_argument("--verbose", action="store_true", help="show the successful scripts' logs too")
    cli.add_argument("tests", nargs="*", help="optional test names, for example jets simple")
    args = cli.parse_args()
    validate()
    if args.source_only:
        return
    available = {p.stem[6:]: p for p in sorted(ROOT.glob("check_*.py"))}
    if not available:
        cli.error("no test programs found")
    tests = args.tests or list(available)
    for name in tests:
        if name not in available:
            cli.error(f"unknown test {name!r}, choose from {', '.join(available)}")
    print("Python", sys.version.split()[0],
          *(f"{name} {version(name)}" for name in ("numpy", "scipy", "sympy")), flush=True)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               MKL_NUM_THREADS="1", BLIS_NUM_THREADS="1")
    failed = []
    before = monotonic()
    for name in tests:
        t = monotonic()
        p = subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(available[name])],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           check=False, text=True)
        if p.returncode or args.verbose:
            print(p.stdout.rstrip())
        print(f"{'FAIL' if p.returncode else 'PASS'} {name:<24} {monotonic()-t:6.2f} s", flush=True)
        if p.returncode:
            failed.append(name)
    if failed:
        raise SystemExit("Failures: "+", ".join(failed))
    print(f"{len(tests)} scripts passed in {monotonic()-before:.2f} s. Finite checks only.")


if __name__ == "__main__":
    main()
