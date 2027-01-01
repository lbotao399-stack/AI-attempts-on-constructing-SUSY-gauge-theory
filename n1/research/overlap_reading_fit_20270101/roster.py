"""Compare the exact leaf and data-field rosters at both consumers."""

import re

from replay import pinned_text


def difference(out, research):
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
    current = [[g, "signedSource" if x == "chargeTwo" else x] for g, x in previous]
    for tag, rows in (("previous", previous), ("current", current)):
        if [s.split() for s in re.findall(r"^" + tag + r" (\S+ \S+)$", out, re.M)] != rows:
            raise ValueError(f"unexpected leaf roster: {tag}")
    if out.count("matched OrderedIndex.existence_of_") != 4:
        raise ValueError("missing outer-type comparison")
    retained = re.findall(r"^retained OrderedIndex\.(\w+) (\S+)$", out, re.M)
    names = [("IndexData", x) for g, x in previous if g == "programme" and x not in
             ("chargeTwo", "massComparison", "contact")]
    names.extend(("IndexOpen", x) for x in ("toIndexData", "massComparison", "contact"))
    names.extend(("IndexZero", x) for x in ("toIndexData", "contactZero"))
    if retained != names or re.findall(r"^replaced (\S+ \S+)$", out, re.M) != [("OrderedIndex.IndexData signedSource")]:
        raise ValueError("projection mismatch")
    print("PASS retained projections and programmes. Same theories, selections and names.")
    for mode in ("massless", "programme"):
        old = sum(g in ("family", mode) for g, x in previous)
        new = sum(g in ("family", mode) for g, x in current)
        print(f"leaves {mode}: {old} -> {new}, one signed-test substitution")

    if out.count("PASS signed integral binder comparison") != 1:
        raise ValueError("original-unit signed test shape")
    print("PASS same selectors and ordered zero-mass fields in the charge-two test")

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
        print(f"averaged data {mode}: {len(before)} -> {len(after)}")
        before, after = get("plain_" + mode), get("reduced_" + mode)
        if before != after:
            raise ValueError(f"direct data change: {mode}, {before ^ after}")
        print(f"direct data {mode}: {len(before)} -> {len(after)}")
