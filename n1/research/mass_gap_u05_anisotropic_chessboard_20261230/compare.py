"""Optional independent type and axiom comparison with the second proof in PR 1980."""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import runpy
import tempfile

PIN = "91003b38b6c8956c89554643a3d6c27d40da878d"
BOARD = "n1/research/chessboard_20261230/"
V = runpy.run_path(str(Path(__file__).resolve().with_name("verify.py")))
cat, check = V["CAT"], V["check"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("build", type=Path, help="the primary --out directory, already checked")
    obj = ap.parse_args().build.resolve()
    texts, meta, _, _ = cat["inputs"]()
    V["local"](texts, meta)
    check((obj / "manifest.json").read_bytes() == V["dump"](meta), "primary manifest")
    tree = cat["tree"](PIN)
    common = 0
    for m, data in texts.items():
        check((obj / V["path"](m)).read_bytes() == data, "different source " + m)
        check((obj / V["path"](m, ".olean")).stat().st_size > 0, "object " + m)
        record = meta["sources"][m]
        if record[0] == cat["DAG"]:
            check(tree[record[1]] == record[2], "different graph input " + m)
            common += 1
    check(common == 98, common)
    other, dag = {}, {}
    for p in sorted(tree):
        if p.startswith(BOARD) and p.endswith(".lean"):
            m = p[len(BOARD):-5].replace("/", ".")
            check(re.fullmatch(r"Board\.[A-Za-z]+", m), m)
            data = cat["git"]("show", PIN + ":" + p)
            plain = re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S)
            check(not V["BANNED"].search(plain), m)
            other[m] = data
            dag[m] = [n for n in cat["project_imports"](data) if n != "LatticeDag.Chessboard"]
    check(len(other) == 18, "external module count")
    order = list(TopologicalSorter(dag).static_order())
    check(set(order) == set(other), "unexpected project dependency")
    lean, libs = V["compiler"]()
    with tempfile.TemporaryDirectory(prefix="both-boards-") as tmp:
        stage = Path(tmp) / "compare"
        V["stage_sources"](stage, other, libs)
        for m in order:
            V["compile_one"](stage, lean, [obj, *libs], m)
            print(m, flush=True)
        names = ["Board." + n for n in ("tiling_le_one Setup.word_le val_le mixed_le "
                 "slabs_le chain_refine iterate contract op_le exists_split chessboard").split()]
        names += ["StripBound.chessboard"]
        code = "".join("import " + m + "\n" for m in [*order, V["ENTRY"]])
        for name in names[-2:]:
            code += ("example : ∀ (P : LatticeGap.Programme) (E : LatticeDag.FieldNodes.Euclid P), "
                     "LatticeDag.FieldNodes.Chessboard P E := " + name + "\n")
        code += "".join("#print axioms " + n + "\n" for n in names)
        (stage / "Compare.lean").write_text(code)
        V["compile_one"](stage, lean, [obj, *libs], "Compare", names)
    print("PASS 98 graph sources identical, 18 Board modules, both exact types, 12 axiom checks")


if __name__ == "__main__":
    main()
