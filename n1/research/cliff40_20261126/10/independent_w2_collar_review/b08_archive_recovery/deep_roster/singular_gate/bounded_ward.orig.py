"""Sample the three physical Ward masses with one positive cofactor envelope."""

import argparse
from fractions import Fraction
import os
import numpy as np
from markov import emit
from ward_sample import measure
from wilson_gauge import geometry, initial, sweep


def reweight(measurements):
    """Return log envelope and signed insertions, with the unit entry first."""
    logs = np.array([item["log_abs_pf"] for item in measurements])
    signs = np.array([item["sign"] for item in measurements])
    marks = np.array([[1.0, *np.ravel(item["channels"])] for item in measurements])
    if (
        not np.all(np.isfinite(logs))
        or not np.all(np.isfinite(marks))
        or not np.all(np.isin(signs, (-1, 1)))
    ):
        raise ArithmeticError("Nonfinite mass measurement or invalid Pfaffian sign")
    maximum = np.max(np.abs(marks), axis=1)
    # Subtract one common log Pfaffian before combining the three masses.
    # This preserves small channel variation even when all logarithms are large.
    reference = max(logs)
    shifted = logs - reference + np.log(maximum)
    log_sum = np.logaddexp.reduce(shifted)
    probabilities = np.exp(shifted - log_sum)
    bounded = signs[:, None] * probabilities[:, None] * (marks / maximum[:, None])
    assert np.max(np.abs(bounded)) <= 1.0
    return float(reference + log_sum), bounded


def observation(u, geo, masses, origins, measurement=measure):
    records = [measurement(u, geo, float(m), origins) for m in masses]
    log_envelope, bounded = reweight(records)
    action = 6 * len(u) * records[0]["plaquette_price"]
    return log_envelope, bounded, action, max(r["source_residual"] for r in records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--center", type=Fraction, required=True)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--steps", type=int, required=True)
    parser.add_argument("--fraction", type=float, default=0.5)
    parser.add_argument("--warmup", type=int, default=256)
    parser.add_argument("--beta", type=float, default=8.0)
    parser.add_argument("--haar-probability", type=float, default=1 / 64)
    parser.add_argument("--all-origins", action="store_true", help="Contract the full time-zero spatial slice in eight columns")
    args = parser.parse_args()
    if not (
        0 < args.haar_probability <= 1
        and 0 < args.fraction <= 1
        and np.isfinite(args.beta)
        and args.beta >= 0
        and args.steps > 0
        and args.warmup >= 0
    ):
        parser.error("Invalid refresh probability, coupling or run length")
    side = 6
    origins = (0, 21, 111, 126)
    masses = tuple(args.center + Fraction(s, 5184) for s in (-1, 0, 1))
    seed = args.seed + int(os.environ.get("SLURM_PROCID", 0))
    rng = np.random.default_rng(seed)
    geo = geometry(side)
    measurement = measure
    if args.all_origins:
        from spatial_ward import measure_spatial_average
        measurement = measure_spatial_average
        origins = tuple(map(int, np.flatnonzero(geo[0][:, 0] == 0)))
    u = initial(side, rng, hot=bool(seed % 2))
    for _ in range(args.warmup):
        sweep(u, geo, args.beta, rng)
    current = observation(u, geo, masses, origins, measurement)
    meta = dict(
        job=os.environ.get("SLURM_JOB_ID", "local"),
        seed=seed,
        side=side,
        beta=args.beta,
        masses=list(map(str, masses)),
        source_sites=origins,
        haar_probability=args.haar_probability,
        pure_sweeps=args.warmup,
        fraction=args.fraction,
    )
    for step in range(args.steps + 1):
        proposal = "initial"
        accept = True
        trial = current
        if step:
            independent = rng.random() < args.haar_probability
            if independent:
                proposal = "haar"
                candidate = initial(side, rng, hot=True)
            else:
                proposal = "wilson"
                candidate = u.copy()
                sweep(candidate, geo, args.beta, rng, fraction=args.fraction)
            trial = observation(candidate, geo, masses, origins, measurement)
            delta = trial[0] - current[0]
            if independent:
                delta -= args.beta * (trial[2] - current[2])
            accept = np.log(rng.random()) < delta
            if accept:
                u, current = candidate, trial
        emit(
            dict(
                **meta,
                kind="bounded_ward",
                step=step,
                proposal=proposal,
                accepted=bool(accept),
                log_envelope=current[0],
                wilson_price=current[2],
                trial_residual=trial[3],
                signed_weight=current[1][:, 0].tolist(),
                signed_channels=current[1][:, 1:].reshape(3, 3, 3, 2).tolist(),
            )
        )


if __name__ == "__main__":
    main()
