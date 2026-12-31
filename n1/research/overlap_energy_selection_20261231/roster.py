"""Compare the exact leaf and data-field rosters at both consumers."""

import re

from replay import pinned_text


def difference(out, research):
    op = research / "lattice_gap_open_20261230"
    # Compare #open_leaves with its historical list, even when the live
    # checklist counts a newer theorem. The original SHA stays mandatory.
    census = pinned_text(research / "overlap_lattice_symmetries_20261231/original.txt",
                         "f649a3cab3c85fff15c2aec96e12dbacaa59d3e19c4dd9a3aabc7e3000d95fdc")
    original = pinned_text(op / "conditions.txt",
                           "f8ea38750627bfdeb0505cc4bad866c4672d6cd0ef974c284cdaee8625f3cb24")
    leaves = [s.split()[:2] for s in census.splitlines() if s.strip()]
    zero = [x for g, x in leaves if g == "programme" and x not in ("massComparison", "contact")]
    expected = leaves + [["massless", x] for x in zero + ["contactZero"]]
    if ["family", "growth"] not in expected:
        raise ValueError("no old EnergyGrowth leaf")
    after = [row for row in expected if row != ["family", "growth"]]
    for tag, rows in (("open", expected), ("after", after)):
        if [s.split() for s in re.findall(r"^" + tag + r" (\S+ \S+)$", out, re.M)] != rows:
            raise ValueError(f"unexpected leaf roster: {tag}")
    if out.count("matched SlopeSelection.final_of_") != 4:
        raise ValueError("missing outer-type comparison")
    if re.findall(r"^retained (\S+)$", out, re.M) != [x for g, x in after if g == "family"]:
        raise ValueError("projection mismatch")
    for mode in ("massless", "programme"):
        old = sum(g in ("family", mode) for g, x in expected)
        new = sum(g in ("family", mode) for g, x in after)
        print(f"leaves {mode}: {old} -> {new}, removed only family.growth")

    def get(tag):
        items = re.findall(r"^" + tag + r" (\S+)$", out, re.M)
        if not items or len(set(items)) != len(items):
            raise ValueError(f"missing or duplicate field in {tag}")
        return set(items)

    raw = {s.split()[1] for s in original.splitlines() if s.strip()}
    if get("condition") != raw or get("old_zero") != raw:
        raise ValueError("input data list differs")
    for mode in ("zero", "open"):
        before, after = get("old_" + mode), get("new_" + mode)
        if mode == "open" and before != {n for n in raw if not n.startswith("LatticeOpen.Massless.")}:
            raise ValueError("residual data list differs")
        if before != after:
            raise ValueError(f"averaged data change: {mode}, {before ^ after}")
        print(f"averaged data {mode}: {len(before)} -> {len(after)}")
        before, after = get("plain_" + mode), get("reduced_" + mode)
        if before != after:
            raise ValueError(f"direct data change: {mode}, {before ^ after}")
        print(f"direct data {mode}: {len(before)} -> {len(after)}")
