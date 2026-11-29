"""Replay the first split Metropolis decision on a common four-origin and full-origin path."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from analyze_bounded_ward import read_chains
from replay_origin_starts import compare
from ward_origin_orbit import measure_origins, orbit_envelopes, translated_quartets
from wilson_gauge import geometry, initial, sweep


def replay(four, full, seed):
    old, old_sha = read_chains(four)
    new, new_sha = read_chains(full, all_origins=True)
    a, b = old[seed], new[seed]
    count = min(len(a), len(b))
    split = next((i for i in range(1, count) if a[i]["accepted"] != b[i]["accepted"]), None)
    if split is None:
        raise ValueError("No split decision on the common recorded window for this seed")
    if a[0]["masses"] != b[0]["masses"] or a[0]["wilson_price"] != b[0]["wilson_price"]:
        raise ValueError("The initial laws use different mass windows or initial fields")
    geo = geometry(6)
    cosets = translated_quartets(geo)
    rng = np.random.default_rng(seed)
    u = initial(6, rng, hot=bool(seed%2))
    for _ in range(a[0]["pure_sweeps"]):
        sweep(u, geo, a[0]["beta"], rng)
    for i in range(1, split+1):
        independent = rng.random() < a[0]["haar_probability"]
        name = "haar" if independent else "wilson"
        if not (name == a[i]["proposal"] == b[i]["proposal"]):
            raise ValueError(f"Random proposal mismatch at step {i}")
        if independent:
            candidate = initial(6, rng, hot=True)
        else:
            candidate = u.copy()
            sweep(candidate, geo, a[0]["beta"], rng, fraction=a[0]["fraction"])
        draw = float(rng.random())
        if i < split:
            if a[i]["wilson_price"] != b[i]["wilson_price"]:
                raise ValueError(f"Common retained histories differ at step {i}")
            if a[i]["accepted"]:
                u = candidate

    fields = []
    for gauge in (u, candidate):
        records = [measure_origins(gauge, geo, float(Fraction(m))) for m in a[0]["masses"]]
        weights = orbit_envelopes(records, geo)
        log_scale = weights["log_pf_reference"]+weights["log_unit"]
        fields.append(dict(records=records, four=[r["channels"][cosets[0]].mean(axis=0) for r in records],
                           full=[r["channels"].mean(axis=0) for r in records],
                           log_four=log_scale+np.log(weights["four"][0]), log_full=log_scale+np.log(weights["full"]),
                           action=6*len(u)*records[0]["plaquette_price"]))
    current, trial = fields
    comparisons, probabilities = {}, {}
    for label, rows in (("four",a),("full",b)):
        retained = trial if rows[split]["accepted"] else current
        comparisons[label] = [compare(current["records"],current[label],rows[split-1]),
                              compare(retained["records"],retained[label],rows[split])]
        if (abs(current["action"]-rows[split-1]["wilson_price"]) > 2e-8
                or abs(retained["action"]-rows[split]["wilson_price"]) > 2e-8):
            raise ValueError("The reconstructed Wilson actions differ")
        change = trial["log_"+label] - current["log_"+label]
        if independent:
            change -= a[0]["beta"]*(trial["action"] - current["action"])
        probability = np.exp(min(0.,change))
        if (draw < probability) != rows[split]["accepted"]:
            raise ValueError("Recomputed probability differs from the stored decision")
        probabilities[label] = float(probability)
    return dict(four_origin_sha256=old_sha, all_origin_sha256=new_sha, seed=seed, step=split,
                proposal=name, masses=a[0]["masses"], uniform_draw=draw, acceptance_probabilities=probabilities,
                accepted=dict(four=a[split]["accepted"],full=b[split]["accepted"]), comparisons=comparisons,
                current_pfaffian_signs=[r["sign"] for r in current["records"]],
                trial_pfaffian_signs=[r["sign"] for r in trial["records"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("four_origin_checkpoint", type=Path)
    parser.add_argument("all_origin_checkpoint", type=Path)
    parser.add_argument("--seed", type=int, default=819003)
    args = parser.parse_args()
    print(json.dumps(replay(args.four_origin_checkpoint,args.all_origin_checkpoint,args.seed), indent=2))
