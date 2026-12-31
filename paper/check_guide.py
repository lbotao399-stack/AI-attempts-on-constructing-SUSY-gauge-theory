#!/usr/bin/env python3
"""Read-only checks for the article guide. No Lean build or network access."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# Keep the suites explicit. Never infer a command to run from the prose.
GROUPS = {
    "fields": ("finite", "frames", "chiral", "ordered", "fock"),
    "measure": ("conditional", "large", "low_modes", "susceptibility", "time_separation", "moving_times"),
    "reflection": ("reflection", "auxiliary", "auxiliary_mass", "holonomy", "plane_weight", "finite_column"),
    "flow": ("screening", "transfer"),
}


def check_link(doc, raw):
    url = urlsplit(raw)
    if url.scheme or url.netloc:
        return False
    path = (doc.parent / unquote(url.path)).resolve() if url.path else doc
    fragment = unquote(url.fragment)
    if not path.is_relative_to(ROOT) or not path.exists():
        raise ValueError("missing local destination")
    if fragment and path.suffix == ".md":
        titles = re.findall(r"^#+\s+(.*)$", path.read_text(), re.M)
        anchors = {re.sub(r"[^\w \-]", "", t.lower()).replace(" ", "-") for t in titles}
        if fragment not in anchors:
            raise ValueError("missing section")
    if fragment and path.suffix in (".lean", ".tex", ".py", ".json"):
        region = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
        if not region or not 1 <= int(region[1]) <= int(region[2] or region[1]) <= len(path.read_text().splitlines()):
            raise ValueError("invalid line range")
    return True


def check_guide():
    documents = [ROOT / "README.md", ROOT / "formal/README.md", *sorted(HERE.rglob("*.md"))]
    bad, count = [], 0
    for doc in documents:
        for line, row in enumerate(doc.read_text().splitlines(), 1):
            for raw in re.findall(r"\]\(([^)]+)\)", row):
                try:
                    count += check_link(doc, raw)
                except ValueError as exc:
                    bad.append(f"{doc.relative_to(ROOT)}:{line}: {exc} {raw}")
    if bad:
        raise SystemExit("\n".join(bad))
    print(f"Matched {count} local links in {len(documents)} files.", flush=True)


def run(path, *args):
    print(f"Checking {path}", flush=True)
    subprocess.run([sys.executable, "-I", "-B", str(HERE / path), *args], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", default="guide",
                        choices=("guide", *GROUPS, "ward", "all"),
                        help="default: links, source map, cold read and score consistency")
    args = parser.parse_args()
    if args.group in ("guide", "all"):
        check_guide()
        run("check_map.py")
        run("check_read.py")
        run("score.py", "--check")
    for name, tests in GROUPS.items():
        if args.group in (name, "all"):
            for test in tests:
                run(f"check_{test}.py")
    if args.group in ("ward", "all"):
        run("ward/check_spinors.py")
        run("ward/test_audit.py")
    if args.group == "all":
        run("test_compile.py")
    print("PASS. These checks do not replay Lean proofs or verify external links.")


if __name__ == "__main__":
    main()
