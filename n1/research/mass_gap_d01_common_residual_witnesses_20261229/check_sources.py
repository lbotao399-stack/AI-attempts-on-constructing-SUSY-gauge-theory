#!/usr/bin/env python3
"""Check local references and the source snapshot for the refitted witness packet."""
import argparse
import hashlib
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parents[1]
INPUT = "3440473a3b3fde16615456e17d7ae9a1840252b9"
NOVEMBER = "693327be07b624cd7c98344da10f6c6bab533fbb"


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def references():
    external = set()
    total = 0
    for source in sorted(HERE.glob("*.md")):
        s = source.read_text(encoding="utf-8")
        math = re.sub(r"```.*?```", "", s, flags=re.S)
        if math.count("$$") % 2 or math.count("$") % 2:
            raise ValueError(f"Unbalanced math in {source.name}")
        for ref in re.findall(r"\]\(([^()\s]+)\)", s):
            if ref.startswith("https://"):
                continue
            if "#" in ref or ref.startswith("/"):
                raise ValueError(f"Use a direct relative file link for {ref}")
            p = (HERE / ref).resolve(strict=True)
            if not p.is_file() or not p.is_relative_to(RESEARCH.parent):
                raise ValueError(ref)
            total += 1
            if p.parent != HERE:
                external.add(p.relative_to(RESEARCH.parent).as_posix())
    return total, external


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true", help="also read the pinned commit")
    parser.add_argument("--november", type=Path, help="optional path to the cited PDF")
    args = parser.parse_args()
    total, external = references()
    pairs = [line.split("  ", 1) for line in (HERE / "sources.sha256").read_text().splitlines()]
    pins = {p: sha for sha, p in pairs}
    if len(pairs) != len(pins) or set(pins) != external:
        raise ValueError(f"Unexpected pin set {set(pins) ^ external} or repeated path")
    # Use a single git process on the full list for repositories with large histories.
    if args.git:
        specs = "".join(f"{INPUT}:n1/{p}\n" for p in pins)
        data = subprocess.check_output(["git", "cat-file", "--batch-check=%(objectname)"],
                                       cwd=ROOT, input=specs, text=True)
        ids = dict(zip(pins, data.splitlines(), strict=True))
    for p, sha in pins.items():
        data = (RESEARCH.parent / p).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"Source differs from manifest: {p}")
        if args.git and ids[p] != blob(data):
            raise ValueError(f"Source differs from {INPUT}: {p}")
    print(f"Checked {total} local links, {len(pins)} source digests")
    if args.git:
        print(f"Matched {len(pins)} Git blobs at {INPUT}")
    if args.november:
        if blob(args.november.read_bytes()) != NOVEMBER:
            raise ValueError("November PDF differs from the cited Git blob")
        print(f"Matched November PDF {NOVEMBER}")


if __name__ == "__main__":
    main()
