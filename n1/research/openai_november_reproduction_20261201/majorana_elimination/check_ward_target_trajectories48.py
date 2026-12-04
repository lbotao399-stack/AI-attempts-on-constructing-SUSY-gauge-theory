"""Replay the target-coupling Ward readings on the two specified temporal origins."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import log

from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import center_rows, certified
from check_ward_matched_large_clocks import certified_planes, decimal_bounds, determinant, mean, mean_rows, packet_pins
from check_ward_matched_parent_orbit import pinned
from check_ward_parent_and_chains48 import empirical, lift_defect, products, raw_rows


def target_rows(packet, chain, sign, parent, job_id):
    suffix = "minus" if sign < 0 else "plus"
    run = packet["runs"][f"b08-correct04-48-{chain}-{suffix}"]
    job, status, cpus, elapsed = run["account"].split("|")
    assert job == str(job_id) and status == "COMPLETED" and cpus == "48" and int(elapsed) > 0
    assert run["exit"] == "0"
    header, settings, field, move, lift, *observations = raw_rows(run)
    seed = 4624800 + chain
    assert header == dict(period=48, seed=seed, sign=sign, input_sha256=parent,
                          steps=4, batches=1)
    cfg = settings["simulation_input"].splitlines()
    beta = format(4*log(48), ".17g")
    assert settings["beta"] == beta and cfg.count(" beta = "+beta) == 1
    assert settings["gauge_log"].endswith("type = gauge, beta = "+format(float(beta), ".6f"))
    for axis in "TXYZ":
        assert "GLB_"+axis+" = 48" in cfg
    sea = format(sign/2592, ".17g")
    assert cfg.count(" mass = "+sea) == 1 and " type = rhmc" in cfg
    assert " n = 1" in cfg and " d = 4" in cfg
    assert "gauge start = b08n0" in cfg and "rlx_seed = "+str(seed) in cfg
    assert "last conf = +4" in cfg and "tlen = "+format(.06, ".17g") in cfg
    assert field["steps"] == 4 and field["seed"] == seed
    assert field["configuration"].endswith("b"+format(float(beta), ".6f")+"m"+format(-sign/2592, ".6f")+"n4")
    assert len(move["decisions"]) == 4
    assert all(z.endswith(("Configuration accepted.", "Configuration rejected.")) for z in move["decisions"])
    assert field["accepted"] == sum(z.endswith("Configuration accepted.") for z in move["decisions"])
    assert field["sha256"] != parent and move["parent_links"] != move["child_links"]
    assert [row["origin"] for row in observations] == [0,24]
    assert all(row["field_sha256"] == field["sha256"] for row in observations)
    scan = lift["lift"]
    defect = lift_defect(scan, field["sha256"], 48, F(1,100000))
    direct = []
    sectors = []
    for row in observations:
        ward, h = row["ward"], row["origin"]
        direct.append(certified(ward, h, 48, sign))
        plane = certified_planes(ward, F(sign,2592), range(-16,32))
        readings(plane, direct[-1])
        sectors.append(plane)
    # The two included origins map to each other at the midpoint.
    for spin, sink, source in product((-1,1), "EB", "EB"):
        left = sectors[0][8,spin,sink,source]
        right = sectors[1][8,-spin,source,sink]
        assert max(left[0][0],right[0][0]) <= min(left[0][1],right[0][1])
        assert max(left[1][0],-right[1][1]) <= min(left[1][1],-right[1][0])
    return center_rows(mean_rows(direct), defect), field["accepted"], max(scan["redistributed_floors"])


def linear_form(terms):
    return tuple(sum(c*box[end if c >= 0 else 1-end] for c, box in terms) for end in (0,1))


def compare_inputs(minus, plus):
    left = raw_rows(minus)
    right = raw_rows(plus)
    assert left[0] == dict(right[0], sign=-1)
    for run, rows in ((plus, right), (minus, left)):
        hashes = [sha256(line.encode()).hexdigest() for line in run["raw"].splitlines(keepends=True)]
        if run is plus:
            assert hashes == run["row_sha256"]
        assert len(hashes) == len(rows) == 7
        assert rows[2]["accepted"] == 4
    negative, positive = (rows[1]["simulation_input"] for rows in (left,right))
    old, new = (format(sign/2592, ".17g") for sign in (-1,1))
    assert negative.count(old) == positive.count(new) == 3
    assert negative.replace(old,new) == positive
    assert left[3]["parent_links"] == right[3]["parent_links"]
    assert left[3]["child_links"] != right[3]["child_links"]
    assert left[2]["sha256"] != right[2]["sha256"]


def electric_diagonal(run, sign):
    _, _, field, _, lift, *observations = raw_rows(run)
    defect = lift_defect(lift["lift"], field["sha256"], 48, F(1,100000))
    # Average real entries at 17 and its reflected clock 31 for both origins.
    keys = ((1,1,"E","E"), (15,-1,"E","E"))
    entries = []
    for observation in observations:
        planes = certified_planes(observation["ward"], F(sign,2592), range(-16,32))
        entries.extend(planes[k][0] for k in keys)
    lo, hi = mean(entries)
    return lo-4*36*105*defect, hi+4*36*105*defect


def two_parent_signs(direct, electric):
    cuts = (F(-13163,10**5), F(-13113,10**5), F(91264,10**5))
    witness = F(-13,99)
    expected = {-1: ((-179,-94), (96263,96350)), 1: ((225,305), (95880,95961))}
    for sign in (-1,1):
        first, second = direct[sign][:2]
        for index, col in enumerate((1,0)):
            a = determinant(first[col], first[col+1])
            c = determinant(second[col], second[col+1])
            b = mean([determinant(first[col], second[col+1]), determinant(second[col], first[col+1])])

            def evaluate(x):
                return linear_form([((1-x)**2,a), (2*x*(1-x),b), (x*x,c)])

            assert decimal_bounds(evaluate(witness),10**18) == expected[sign][index]
            if col == 1:
                assert a[0] > 0 and linear_form([(1,a),(-2,b),(1,c)])[1] < 0
                if sign > 0:
                    assert evaluate(cuts[0])[1] < 0 and evaluate(cuts[2])[1] < 0
                else:
                    assert evaluate(cuts[1])[0] > 0 and evaluate(cuts[2])[0] > 0
        u, v = electric[sign][:2]
        assert v[0] > u[1]
        lo = linear_form([(1-cuts[0],u),(cuts[0],v)])[0]
        hi = linear_form([(1-cuts[1],u),(cuts[1],v)])[1]
        assert decimal_bounds((lo,hi),10**12) == {-1:(-52702,-52626), 1:(-51846,-51771)}[sign]


def replay():
    original = pinned("ward_matched_clocks48.json.xz", packet_pins[48])
    minus = pinned("ward_target_trajectories48.json.xz",
                   "f8b2752b6c1c78a6de0f1570422322f59e3a7f54c6769e95423f5b084388985f")
    plus = pinned("ward_target_positive48.json.xz",
                  "d344cf084b3d29a99e961c5b3e4183b8195b06337effd4dcfa811c11e20d7eaa")
    panels = {-1: [], 1: []}
    electric = {-1: [], 1: []}
    for chain, job in zip((0,1,3), (6147758,6147759,6147760), strict=True):
        prior = raw_rows(original["runs"][f"b08-queue04-48-{chain}-minus"])
        parent = prior[0]["input_sha256"]
        row, accepted, floor = target_rows(minus, chain, -1, parent, job)
        panels[-1].append(row)
        print("minus", chain, accepted, floor, products(row))
        if chain in (0,1):
            name = f"b08-correct04-48-{chain}-"
            compare_inputs(minus["runs"][name+"minus"], plus["runs"][name+"plus"])
            row, accepted, floor = target_rows(plus, chain, 1, parent, (6148444,6148445)[chain])
            panels[1].append(row)
            print("plus", chain, accepted, floor, products(row))
            for packet, sign, suffix in ((minus,-1,"minus"), (plus,1,"plus")):
                electric[sign].append(electric_diagonal(packet["runs"][name+suffix],sign))
    assert set(plus["runs"]) == {f"b08-correct04-48-{i}-plus" for i in (0,1)}
    expected = {-1: (((492591,492641),(428618,428687)), ((251334,251384),(-7447,-7378))),
                 1: (((483212,483258),(418567,418631)), ((246609,246655),(-6676,-6612)))}
    for sign in (-1,1):
        actual = tuple(empirical(panels[sign][:2], distinct) for distinct in (True,False))
        assert actual == expected[sign]
        print("two matched parents", sign, actual)
    two_parent_signs(panels, electric)
    for distinct in (True, False):
        print("three negative parents", "distinct" if distinct else "independent", empirical(panels[-1], distinct))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
