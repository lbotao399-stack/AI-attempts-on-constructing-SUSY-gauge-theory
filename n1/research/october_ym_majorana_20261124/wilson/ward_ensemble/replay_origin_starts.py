"""Reconstruct the four original thermal starts and both archived sets of bounded marks."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from analyze_bounded_ward import read_chains
from bounded_ward import reweight
from ward_origin_orbit import measure_origins, orbit_envelopes, translated_quartets
from wilson_gauge import geometry, initial, sweep


def compare(records, means, row):
    log_envelope, bounded = reweight([dict(r, channels=v) for r, v in zip(records, means, strict=True)])
    reference = np.column_stack((row["signed_weight"], np.asarray(row["signed_channels"]).reshape(3, 18)))
    error = float(np.max(abs(bounded-reference)))
    log_error = float(abs(log_envelope-row["log_envelope"]))
    if error > 2e-9 or log_error > 2e-8:
        raise ValueError(f"Initial field mismatch at {row['seed']}: {error}, {log_error}")
    return dict(maximum_signed_mark_error=error, log_envelope_error=log_error)


def replay(four, full):
    old, old_digest = read_chains(four)
    new, new_digest = read_chains(full, all_origins=True)
    geo = geometry(6)
    cosets = translated_quartets(geo)
    result = dict(four_origin_rows_sha256=old_digest, full_origin_rows_sha256=new_digest, fields=[])
    for seed in sorted(old):
        first = old[seed][0]
        other = new[seed][0]
        if first["masses"] != other["masses"] or first["wilson_price"] != other["wilson_price"]:
            raise ValueError("Archived initial fields or mass lists differ")
        rng = np.random.default_rng(seed)
        u = initial(6, rng, hot=bool(seed%2))
        for _ in range(first["pure_sweeps"]):
            sweep(u, geo, first["beta"], rng)
        records = [measure_origins(u, geo, float(Fraction(m))) for m in first["masses"]]
        price_error = abs(6*len(u)*records[0]["plaquette_price"] - first["wilson_price"])
        if price_error > 2e-8:
            raise ValueError(f"Wilson action mismatch at seed {seed}")
        four_means = [r["channels"][cosets[0]].mean(axis=0) for r in records]
        full_means = [r["channels"].mean(axis=0) for r in records]
        checks = [compare(records, four_means, first), compare(records, full_means, other)]
        weights = orbit_envelopes(records, geo)
        quartet = weights["four"]
        common = weights["vacuum"]
        acceptance = weights["full"]/quartet.mean()
        if not (0 < acceptance <= 1+1e-13):
            raise ValueError("Orbit acceptance lies outside its rounding tolerance")
        result["fields"].append(dict(seed=seed, masses=first["masses"], pfaffian_signs=[r["sign"] for r in records],
            wilson_action_error=float(price_error), four_origin_check=checks[0], full_origin_check=checks[1],
            max_adjoint_residual=max(r["source_residual"] for r in records),
            quartets=len(quartet), vacuum_saturated_quartets=int(np.count_nonzero(quartet==common)),
            minimum_quartet_over_vacuum=float(quartet.min()/common),
            maximum_quartet_over_vacuum=float(quartet.max()/common),
            full_over_vacuum=float(weights["full"]/common),
            orbit_acceptance=float(acceptance)))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("four_origin_checkpoint", type=Path)
    parser.add_argument("all_origin_checkpoint", type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.four_origin_checkpoint,args.all_origin_checkpoint), indent=2))
