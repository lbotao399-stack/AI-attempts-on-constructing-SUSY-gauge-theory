"""Replay the target-coupling Ward readings on the two specified temporal origins."""
from fractions import Fraction as F
from itertools import product
from math import log

from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import center_rows, certified
from check_ward_matched_large_clocks import certified_planes, mean_rows, packet_pins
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


def replay():
    original = pinned("ward_matched_clocks48.json.xz", packet_pins[48])
    packet = pinned("ward_target_trajectories48.json.xz",
                    "f8b2752b6c1c78a6de0f1570422322f59e3a7f54c6769e95423f5b084388985f")
    panel = []
    for chain, job in zip((0,1,3), (6147758,6147759,6147760), strict=True):
        prior = raw_rows(original["runs"][f"b08-queue04-48-{chain}-minus"])
        row, accepted, floor = target_rows(packet, chain, -1, prior[0]["input_sha256"], job)
        panel.append(row)
        print(chain, accepted, floor, products(row))
    for distinct in (True, False):
        print("distinct" if distinct else "independent", empirical(panel, distinct))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
