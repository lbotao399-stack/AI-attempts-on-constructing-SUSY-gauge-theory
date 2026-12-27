"""Verify source bytes and receipts. Supply --replay to run all computations."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = "0d9f05203b3f9541830535dd9acb488aef6368af"


def require(test, detail):
    if not test:
        raise ValueError(detail)


def verify(name, base, count, upstream=False):
    seen = set()
    for line in (HERE / name).read_text().splitlines():
        digest, filename = line.split()
        path = (base / filename).resolve()
        require(path.is_relative_to(base) and path not in seen, filename)
        seen.add(path)
        if path.is_file() and sha256(path.read_bytes()).hexdigest() == digest:
            continue
        require(upstream, filename)
        raw = subprocess.check_output(["git", "show", PIN+":"+filename], cwd=ROOT)
        require(sha256(raw).hexdigest() == digest, filename)
    require(len(seen) == count, name)
    if not upstream:
        require(seen == {p for p in HERE.iterdir() if p.is_file() and
                         p.name != name and p.suffix in {".md", ".py", ".txt", ".sha256"}},
                "unexpected or missing payload")
    print(name, count, "checked")


def ranks():
    h = (HERE / "hodge14.txt").read_text()
    f = (HERE / "forward.txt").read_text()
    d = (HERE / "diagrams.txt").read_text()
    require(h.endswith("Hodge injectivity PASS\n") and f.endswith("PASS\n") and
            d.endswith("Exact integer certificate PASS\n"), "incomplete run")
    pairs = [tuple(map(int, x)) for x in re.findall(
        r"projected forward ranks, trials (\d+) (\d+) \d+", f)]
    hodge = [tuple(map(int, x)) for x in re.findall(
        r"(?m)^N r b 14 8 \d+ .+ rank\(pair\) (\d+) (\d+) (\d+) (\d+)$", h)]
    require(len(pairs) == 2 and len(hodge) == 4, "block count")
    for i, (dim, inc, out, joint) in enumerate(hodge):
        require(dim == joint == inc+out, i)
        if i < 2:
            require((inc, out) == pairs[i], i)
        section = d.split("h "+str(i)+" weights ")[1].split("\nh ")[0]
        require(section.splitlines()[0].endswith(" singlets "+str(dim)), i)
        minors = [(int(r), int(n), int(v)) for r, n, v in re.findall(
            r"(?m)^r (\d+) size (\d+) det (-?\d+)$", section)]
        require([(r, n) for r, n, _ in minors] == ([(7, inc), (8, out)] if dim else []), i)
        require(all(value != 0 for _, _, value in minors), i)
    print("Three rank calculations agree", hodge)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    verify("FILES.sha256", HERE, 16)
    verify("UPSTREAM.sha256", ROOT, 7, upstream=True)
    ranks()
    if args.replay:
        for stem in ("hodge14", "forward", "diagrams", "product"):
            run = subprocess.run([sys.executable, "-I", "-B", "-W", "error",
                                  str(HERE / (stem+".py"))],
                                 capture_output=True, cwd=HERE, check=True)
            require(not run.stderr and run.stdout == (HERE / (stem+".txt")).read_bytes(), stem)
            print(stem, "replayed")
