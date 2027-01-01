"""Compare the exact leaf and data-field rosters at both consumers."""

import re

from replay import pinned_text


def difference(out, research):
    if out.count("only pressure floor changed for PressureWindow.interval_of_") != 4:
        raise ValueError("did not match all four interval statements and their FinalAE applications")
    if out.count("only interval test expanded for PressureDrift.interval_of_") != 4:
        raise ValueError("missing comparison for the four finite trial applications")
    print("PASS fixed-area and trial extension in four interval statements")
    if out.count("only signed source changed for SignedPressure.interval_of_") != 4:
        raise ValueError("did not match the four signed source applications")
    print("PASS replacing only FullPressure by Source in four interval statements")
    if out.count("same inputs for SelectedVacua.covered_of_") != 4:
        raise ValueError("missing comparison with the four coverage theorems")
    if out.count("strict output for SelectedVacua.final_massless_of_") != 2:
        raise ValueError("missing comparison for the exact-zero target")
    print("PASS four unchanged input telescopes and two exact massless targets")
    op = research / "lattice_gap_open_20261230"
    census = pinned_text(research / "overlap_real_slopes_20261231/original.txt",
                         "a8933f970b76e0790fa384f160c0ab784b9968289950eb8c44585468e4164600")
    original = pinned_text(op / "conditions.txt",
                           "f8ea38750627bfdeb0505cc4bad866c4672d6cd0ef974c284cdaee8625f3cb24")
    leaves = [s.split()[:2] for s in census.splitlines() if s.strip()]
    zero = [x for g, x in leaves if g == "programme" and x not in ("massComparison", "contact")]
    expected = leaves + [["massless", x] for x in zero + ["contactZero"]]
    after = [[g, "size" if (g, x) == ("family", "bound") else x]
             for g, x in expected if (g, x) != ("family", "coupling")]
    relabel = {"twist": "visible", "point": "floor"}
    previous = [[g, relabel.get(x, x) if g == "family" else x] for g, x in after]
    previous = [[g, "comparison" if (g, x) == ("family", "visible") else x] for g, x in previous]
    previous = [[g, "onePair" if x == "runningWitness" else x] for g, x in previous]
    previous = [[g, "charged" if x == "onePair" else x] for g, x in previous]
    previous = [[g, "localMultiplet" if x == "halfMultiplet" else x] for g, x in previous]
    previous = [[g, "threeMultiplet" if x == "localMultiplet" else x] for g, x in previous]
    previous = [[g, "twoMultiplet" if x == "threeMultiplet" else x] for g, x in previous]
    previous = [[g, "measuredLaw" if x == "twoMultiplet" else x] for g, x in previous]
    previous = [[g, "stagedFrame" if x == "shortDistanceFrame" else x] for g, x in previous]
    previous = [[g, "chargeTwo" if x == "latticeCharge" else x] for g, x in previous]
    previous = [[g, "turn" if x == "chargeTwo" else x] for g, x in previous]
    current = previous.copy()
    for tag, rows in (("previous", previous), ("current", current)):
        if [s.split() for s in re.findall(r"^" + tag + r" (\S+ \S+)$", out, re.M)] != rows:
            raise ValueError(f"unexpected leaf roster: {tag}")
    if out.count("matched NativeStages.existence_of_") != 4:
        raise ValueError("missing outer-type comparison")
    retained = re.findall(r"^retained NativeStages\.(\w+) (\S+)$", out, re.M)
    names = [("StageData", x) for g, x in previous if g == "programme" and x not in
             ("reflectionPositive", "massComparison", "contact")]
    names.extend(("StageOpen", x) for x in ("toStageData", "massComparison"))
    names.append(("StageZero", "toStageData"))
    replaced = re.findall(r"^replaced NativeStages\.(\w+) (\S+)$", out, re.M)
    if retained != names or replaced != [("StageData", "reflectionPositive"),
                                         ("StageOpen", "contact"), ("StageZero", "contactZero")]:
        raise ValueError("projection mismatch")
    print("PASS unchanged root types modulo three period tests. Matched four existence statements.")
    live = pinned_text(op / "open.txt",
                       "05c12b9ca4ed749727b9d962d6cafa550f4aad72c9e53b42394e734e47e0617d")
    pairs = [s.split()[:2] for s in live.splitlines() if s.strip()]
    # Follow ConditionsLeft.lean. The retained turn field belongs to the data.
    if [r for r in current if r[0] != "massless" and r[1] != "turn"] != pairs:
        raise ValueError("estimate names disagree with the published list")
    for mode in ("massless", "programme"):
        old = sum(g in ("family", mode) and x != "turn" for g, x in previous)
        new = sum(g in ("family", mode) and x != "turn" for g, x in current)
        if old != new or new != (23 if mode == "massless" else 24):
            raise ValueError("unexpected number of estimates")
        print(f"leaves {mode}: {old} -> {new}")
    print("PASS turn retained as a data condition on the same ordered zero map")

    def get(tag):
        items = re.findall(r"^" + tag + r" (\S+)$", out, re.M)
        if not items or len(set(items)) != len(items):
            raise ValueError(f"missing or duplicate field in {tag}")
        return set(items)

    raw = {s.split()[1] for s in original.splitlines() if s.strip()}
    if get("condition") != raw:
        raise ValueError("input data list differs")
    removed = {"LatticeDag.Energy.Formulas." + n for n in ("W_hol", "W_eq", "F_def", "FP_def")}
    raw -= removed
    if get("old_zero") != raw:
        raise ValueError("unexpected zero data")
    for mode in ("zero", "open"):
        before, after = get("old_" + mode), get("new_" + mode)
        if mode == "open" and before != {n for n in raw if not n.startswith("LatticeOpen.Massless.")}:
            raise ValueError("residual data list differs")
        if before != after:
            raise ValueError(f"averaged data change: {mode}, {before ^ after}")
        print(f"averaged data {mode}: {len(before)+1} -> {len(after)+1}")
        before, after = get("plain_" + mode), get("reduced_" + mode)
        if before != after:
            raise ValueError(f"direct data change: {mode}, {before ^ after}")
        print(f"direct data {mode}: {len(before)+1} -> {len(after)+1}")
