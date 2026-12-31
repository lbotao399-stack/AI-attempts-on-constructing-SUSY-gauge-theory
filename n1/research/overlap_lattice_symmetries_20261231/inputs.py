"""List the inputs and reproduce the source lock without consulting any object.
The roster is generated from the repository's open-root and GoT loaders.
This is a separate check of the working tree, including NativeProjection.
"""
import hashlib
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ORDER = "7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6"
SOURCE = "c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4"


def audit():
    import json
    op = runpy.run_path(str(RESEARCH / "lattice_gap_open_20261230/verify.py"))
    gap = op["load"]("statement", op["GAP"] / "verify.py")
    files = op["sources"](gap)
    got = runpy.run_path(str(RESEARCH / "gap_of_theory_20261227/verify.py"))
    lock = json.loads(got["LOCK"].read_bytes())
    paths = {}
    # Pin the ten consumers of the original check. A new entry point
    # in LatticeOpen must not change the input graph of an older proof.
    entry = "Act Choices Conditions Count Final Leaves Massless Scalar Strict Weaker".split()
    pending = [(got["ENTRY"], True)] + [("LatticeOpen." + f, False) for f in entry]
    while pending:
        name, theory = pending.pop()
        if name in paths or name.split(".")[0] in got["EXTERNAL"]:
            continue
        if theory:
            path = (got["HERE"].joinpath(*name.split(".")).with_suffix(".lean")
                    if name.split(".")[0] in got["OURS"] else got["ROOT"] / lock[name]["path"])
            imports = got["header"](re.sub(r"/-.*?-/|--[^\n]*", " ", path.read_text(), flags=re.S))[0]
        else:
            if name not in files:
                continue
            path = files[name]
            imports = re.findall(r"^import (\S+)", path.read_text(), re.M)
        paths[name] = path
        pending.extend((m, theory) for m in imports)
    rows = [f"{m}\t{hashlib.sha256(p.read_bytes()).hexdigest()}\t{p.relative_to(HERE.parents[2])}\n"
            for m, p in sorted(paths.items())]
    digest = hashlib.sha256("".join(rows).encode()).hexdigest()
    if digest != ORDER or len(paths) != 3065:
        raise ValueError(f"upstream source change: {len(rows)} modules, {digest}")
    if __name__ == "__main__" and len(sys.argv) == 2:
        with Path(sys.argv[1]).open("x") as out:
            out.writelines(rows)
    print(f"PASS {len(rows)} files, {digest}")
    return paths


if __name__ == "__main__":
    audit()
