"""Verify all relative proof links at one input and compare their working copies."""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42"


def main():
    external = set()
    for note in sorted(HERE.glob("*.md")):
        body = note.read_text()
        for link in re.findall(r"\]\(([^)\n]+?\.(?:md|lean|json|py)(?:#[^)]*)?)\)", body):
            if link.startswith("https://"):
                continue
            path = (HERE / link.partition("#")[0]).resolve()
            if not path.is_file() or not path.is_relative_to(ROOT):
                raise ValueError((note, link))
            if path.parent != HERE:
                external.add(path.relative_to(ROOT).as_posix())
    if len(external) < 24:
        raise ValueError("missing linked inputs")
    for name in sorted(external):
        data = subprocess.check_output(["git", "show", BASE + ":" + name], cwd=ROOT)
        if data != (ROOT / name).read_bytes():
            raise ValueError("changed input " + name)
    print("PASS", len(external), "distinct input files", BASE)


if __name__ == "__main__":
    main()
