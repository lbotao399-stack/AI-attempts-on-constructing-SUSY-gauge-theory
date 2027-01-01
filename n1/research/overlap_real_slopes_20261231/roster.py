"""Compare the exact leaf and data-field rosters at both consumers."""

import re

from pathlib import Path
from replay import pinned_text


def difference(out, research):
    op = research / "lattice_gap_open_20261230"
    census = pinned_text(Path(__file__).with_name("original.txt"),
                         "a8933f970b76e0790fa384f160c0ab784b9968289950eb8c44585468e4164600")
    original = pinned_text(op / "conditions.txt",
                           "f8ea38750627bfdeb0505cc4bad866c4672d6cd0ef974c284cdaee8625f3cb24")
    leaves = [s.split()[:2] for s in census.splitlines() if s.strip()]
    zero = [x for g, x in leaves if g == "programme" and x not in ("massComparison", "contact")]
    expected = leaves + [["massless", x] for x in zero + ["contactZero"]]
    after = [[g, "size" if (g, x) == ("family", "bound") else x]
             for g, x in expected if (g, x) != ("family", "coupling")]
    for tag, rows in (("previous", expected), ("current", after)):
        if [s.split() for s in re.findall(r"^" + tag + r" (\S+ \S+)$", out, re.M)] != rows:
            raise ValueError(f"unexpected leaf roster: {tag}")
    if out.count("matched RealSlopes.existence_of_") != 4:
        raise ValueError("missing outer-type comparison")
    projections = re.findall(r"^retained RealSlopes\.Five (\S+)$", out, re.M)
    if projections != [x for g, x in after if g == "family" and x != "size"]:
        raise ValueError("projection mismatch")
    for mode in ("massless", "programme"):
        old = sum(g in ("family", mode) for g, x in expected)
        new = sum(g in ("family", mode) for g, x in after)
        print(f"leaves {mode}: {old} -> {new}, removed coupling, bound replaced with size")

    if out.count("removed coupling and replaced bound by size") != 1:
        raise ValueError("size projection not checked")
    print("PASS CouplingRate removed, PartitionSize replaces PartitionBound. Other projections agree.")

    def get(tag):
        items = re.findall(r"^" + tag + r" (\S+)$", out, re.M)
        if not items or len(set(items)) != len(items):
            raise ValueError(f"missing or duplicate field in {tag}")
        return set(items)

    raw = {s.split()[1] for s in original.splitlines() if s.strip()}
    if get("condition") != raw or get("old_zero") != raw:
        raise ValueError("input data list differs")
    removed = {"LatticeDag.Energy.Formulas." + n for n in ("W_hol", "W_eq", "F_def", "FP_def")}
    for mode in ("zero", "open"):
        before, after = get("old_" + mode), get("new_" + mode)
        if mode == "open" and before != {n for n in raw if not n.startswith("LatticeOpen.Massless.")}:
            raise ValueError("residual data list differs")
        if before - after != removed or after - before:
            raise ValueError(f"averaged data change: {mode}, {before ^ after}")
        print(f"averaged data {mode}: {len(before)} -> {len(after)}")
        before, after = get("plain_" + mode), get("reduced_" + mode)
        if before - after != removed or after - before:
            raise ValueError(f"direct data change: {mode}, {before ^ after}")
        print(f"direct data {mode}: {len(before)} -> {len(after)}")
