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
    for prefix in ("open", "after"):
        if [s.split() for s in re.findall(r"^" + prefix + r" (\S+ \S+)$", out, re.M)] != expected:
            raise ValueError(f"changed leaf roster: {prefix}")
    if out.count("matched LatticeCentre.final_of_") != 4:
        raise ValueError("missing outer-type comparison")
    family = sum(s[0] == "family" for s in leaves)
    print(f"leaves both sides: {family} family, {len(zero)+1} zero, {len(leaves)-family} residual")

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
        drop = {"LatticeOpen.AveragedRenorm." + x for x in ("mirror", "centred")}
        if mode == "open" and before != {n for n in raw if not n.startswith("LatticeOpen.Massless.")}:
            raise ValueError("residual data list differs")
        want = {n.replace("LatticeOpen.AveragedRenorm.", "LatticeCentre.Averaged.")
                for n in before - drop}
        if not drop <= before or after != want:
            raise ValueError(f"unexplained change of averaged conditions: {mode}")
        print(f"averaged data {mode}: {len(before)} -> {len(after)}")

        before, after = get("plain_" + mode), get("reduced_" + mode)
        shift = "LatticeDag.BoundsSplit.ScalarConditions."
        drop = {shift + x for x in ("centred", "reflection")}
        want = {n.replace("LatticeDag.OneMap.Renorm.", "LatticeCentre.Reduced.")
                 .replace(shift + "translation", "LatticeCentre.Reduced.translation")
                for n in before - drop}
        if not drop <= before or after != want:
            raise ValueError(f"unexplained change of direct conditions: {mode}, {want ^ after}")
        print(f"direct data {mode}: {len(before)} -> {len(after)}")
