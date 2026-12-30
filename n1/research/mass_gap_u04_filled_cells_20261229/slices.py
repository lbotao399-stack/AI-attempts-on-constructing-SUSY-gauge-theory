"""Extract the statements from the pinned #1713 draft without editing proof bodies."""
from pathlib import Path
import subprocess


HEAD = "5e0a80ac9646c4de27b73fde7bcdbe25926dc53e"
DAG = "ffb7d482ae52bc77835bf53b5a1546620e3ee6ff"
LEAF = "n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean"
STMT = "n1/research/lattice_gap_statement_20261229/LatticeGap/"
DEFS = "n1/research/gap_of_theory_20261227/GoT/Defs.lean"


def source(repo: Path, path: str):
    return subprocess.check_output(
        ["git", "show", HEAD+":"+path], cwd=repo, text=True, encoding="utf-8"
    ).splitlines(keepends=True)


def selected(lines, *bounds):
    return "".join("".join(lines[first-1:last]) for first, last in bounds)


def materialize(repo: Path) -> dict[str, str]:
    fields, limit, final, nodes = (
        source(repo, STMT+n+".lean") for n in ("Fields", "Limit", "Final", "Nodes")
    )
    defs = source(repo, DEFS)
    a = ("import Mathlib.Algebra.FreeAlgebra\n"
         "import Mathlib.Analysis.Calculus.ContDiff.Basic\n"
         "import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic\n"
         "import Mathlib.Analysis.InnerProductSpace.PiL2\n"
         + "".join(fields[1:]))
    b = ("import XuGap.CommonFieldsInput\n"
         "import Mathlib.Analysis.Distribution.SchwartzSpace\n"
         "open scoped SchwartzMap\nnoncomputable section\nnamespace GoT\n"
         + selected(defs, (31, 31), (37, 37)) + "end GoT\nend\n"
         + selected(limit, (3, 100), (122, 125))
         + "end LatticeGap\nend\n"
         + selected(final, (10, 15), (131, 146))
         + "end LatticeGap\nend\n"
         + "noncomputable section\nopen scoped Topology\nopen Filter GoT\n"
           "namespace LatticeGap\n"
         + selected(nodes, (26, 51), (102, 114))
         + "end LatticeGap\n")
    bounds = subprocess.check_output(
        ["git", "show", DAG+":"+LEAF], cwd=repo, text=True, encoding="utf-8"
    ).splitlines(keepends=True)
    c = ("import XuGap.CommonBoundsInput\n"
         "import Mathlib.Data.Int.Interval\n"
         + selected(bounds, (18, 22), (197, 204), (214, 222), (282, 290),
                    (366, 369), (374, 376), (671, 703),
                    (777, 780), (788, 792), (817, 852))
         + "end LatticeDag.BoundsSplit\n")
    return {"CommonFieldsInput": a, "CommonBoundsInput": b, "CellsLeafInput": c}


def audited(repo: Path) -> dict[str, bytes]:
    import re
    result = {}
    for name, text in materialize(repo).items():
        names, ns = [], []
        for kind, n in re.findall(
                r"^(namespace|end|theorem|lemma|def|structure|instance|abbrev|inductive) ([\w.']+)",
                text, flags=re.M):
            if kind == "namespace":
                ns.append(n)
            elif kind == "end":
                if ns.pop() != n:
                    raise ValueError(n)
            else:
                names.append(".".join(ns+[n]))
        if ns or not names or len(names) != len(set(names)):
            raise ValueError(name)
        result[name] = (text+"\n"+"".join("#print axioms "+t+"\n" for t in names)).encode()
    return result
