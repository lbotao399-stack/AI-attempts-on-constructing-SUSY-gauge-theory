"""Optional rebuild of the 3065 inputs. No cached project objects are used."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inputs import audit, RESEARCH


def graph(files, got):
    data, deps = {}, {}
    for name, path in files.items():
        data[name] = path.read_bytes()
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", data[name].decode(), flags=re.S)
        imports = got["header"](plain)[0]
        deps[name] = [i for i in imports if i.split(".")[0] not in got["EXTERNAL"]]
    order = list(TopologicalSorter(deps).static_order())
    if set(order) != set(files):
        raise ValueError(f"unregistered imports: {set(order) - set(files)}")
    return data, deps


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--lean", default="lean")
    args = cli.parse_args()
    base = runpy.run_path(str(RESEARCH / "gap_of_theory_20261227/verify.py"))
    data, deps = graph(audit(), base)
    print("graph", len(data), "modules,", sum(map(len, deps.values())), "project imports")
    if args.out:
        compiler, libs = base["compiler"](args.lean), base["libraries"]([])
        args.out.mkdir(parents=True, exist_ok=False)
        base["compile_all"](compiler, libs, args.out.resolve(), data, deps, args.jobs)
