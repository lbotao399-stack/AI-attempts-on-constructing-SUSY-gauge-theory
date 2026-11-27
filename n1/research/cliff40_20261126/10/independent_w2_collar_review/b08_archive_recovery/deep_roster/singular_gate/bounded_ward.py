"""Sample physical Ward masses with one positive cofactor envelope."""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
import sys
import numpy as np
from markov import emit
from ward_sample import measure
from wilson_gauge import geometry, initial, sweep


def reweight(measurements):
    """Return log envelope and signed insertions, with the unit entry first."""
    if not measurements or any(np.shape(item["channels"]) != (3, 3, 2) for item in measurements):
        raise ValueError("Expected native channels with shape (3, 3, 2) at every mass")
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


class WardObservationUnavailable(ArithmeticError):
    def __init__(self, mass, reason):
        self.mass = str(mass)
        super().__init__(reason)


def observation(u, geo, masses, origins, measurement=measure):
    records = [measurement(u, geo, float(m), origins) for m in masses]
    log_envelope, bounded = reweight(records)
    action = 6 * len(u) * records[0]["plaquette_price"]
    return log_envelope, bounded, action, max(r["source_residual"] for r in records)


def observation_explicit(u, geo, masses, origins, measurement):
    """Inverse-only evaluator for nonsingular masses; fail before MH on missing marks."""
    records = []
    for mass in masses:
        try:
            r = measurement(u, geo, float(mass), origins)
            sign = r["sign"]
            if sign not in (-1, 1) or not math.isfinite(r["log_abs_pf"]):
                raise ArithmeticError("Requires finite log|Pf| and nonzero orientation")
            if np.shape(r["channels"]) != (3, 3, 2) or not np.all(np.isfinite(r["channels"])):
                raise ArithmeticError("Inverse-derived native channels unavailable")
            if not math.isfinite(r["source_residual"]) or r["source_residual"] < 0 or not math.isfinite(r["plaquette_price"]):
                raise ArithmeticError("Nonfinite observable diagnostics")
        except ArithmeticError as exc:
            raise WardObservationUnavailable(mass, str(exc)) from exc
        records.append(r)
    log_envelope, bounded = reweight(records)
    action = 6 * len(u) * records[0]["plaquette_price"]
    return (log_envelope, bounded, action, max(r["source_residual"] for r in records),
            [int(r["sign"]) for r in records])


def explicit_or_stop(u, geo, masses, origins, measurement, *, seed, step, proposal):
    try:
        return observation_explicit(u, geo, masses, origins, measurement)
    except WardObservationUnavailable as exc:
        print(json.dumps(dict(kind="bounded_ward_observation_unavailable",
              seed=seed, step=step, proposal=proposal, mass=exc.mass,
              evaluator="nonsingular_inverse_only", transition_committed=False,
              reason=str(exc)), sort_keys=True), file=sys.stderr)
        raise SystemExit(3) from None


def explicit_roster(text):
    """Parse one comma-separated list of exact rationals, in increasing order."""
    try:
        masses = tuple(Fraction(s.strip()) for s in text.split(","))
        floats = tuple(float(m) for m in masses)
    except (ValueError, ZeroDivisionError, OverflowError):
        raise argparse.ArgumentTypeError("Expected a comma-separated finite rational mass list") from None
    if not 2 <= len(masses) <= 64:
        raise argparse.ArgumentTypeError("Explicit roster requires between 2 and 64 masses")
    if not all(map(math.isfinite, floats)) or any(a >= b for a, b in zip(masses, masses[1:])) or any(a >= b for a, b in zip(floats, floats[1:])):
        raise argparse.ArgumentTypeError("Masses must be strictly increasing and distinguishable in binary64")
    return masses


def pack_signed_marks(bounded, mass_count):
    if bounded.shape != (mass_count, 19):
        raise ArithmeticError("Invalid signed Ward array shape")
    return dict(
        signed_weight=bounded[:, 0].tolist(),
        signed_channels=bounded[:, 1:].reshape(mass_count, 3, 3, 2).tolist(),
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    roster = parser.add_mutually_exclusive_group(required=True)
    roster.add_argument("--center", type=Fraction, help="Legacy center with offsets −1/5184, 0, +1/5184")
    roster.add_argument("--masses", type=explicit_roster, help="Explicit roster; use --masses=-7/8,-13/16,-3/4")
    parser.add_argument("--dry-run", action="store_true", help="Print effective config without initializing a field, RNG, or sampler")
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--steps", type=int, required=True)
    parser.add_argument("--fraction", type=float, default=0.5)
    parser.add_argument("--warmup", type=int, default=256)
    parser.add_argument("--beta", type=float, default=8.0)
    parser.add_argument("--haar-probability", type=float, default=1 / 64)
    parser.add_argument("--all-origins", action="store_true", help="Contract the full time-zero spatial slice in eight columns")
    args = parser.parse_args(argv)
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
    explicit = args.masses is not None
    masses = args.masses if explicit else tuple(args.center + Fraction(s, 5184) for s in (-1, 0, 1))
    seed = args.seed + int(os.environ.get("SLURM_PROCID", 0))
    # In dry-run, describe the canonical source list without creating geometry.
    if args.all_origins:
        origins = tuple(range(side**3))
    mass_strings = list(map(str, masses))
    meta = dict(
        job=os.environ.get("SLURM_JOB_ID", "local"),
        seed=seed,
        side=side,
        beta=args.beta,
        masses=mass_strings,
        source_sites=origins,
        haar_probability=args.haar_probability,
        pure_sweeps=args.warmup,
        fraction=args.fraction,
    )
    record_kind = "bounded_ward"
    if explicit:
        meta["roster_schema"] = "bounded-ward-explicit-v1"
        meta["mass_roster_sha256"] = hashlib.sha256(
            json.dumps(mass_strings, separators=(",", ":")).encode("ascii")
        ).hexdigest()
        record_kind = "bounded_ward_explicit"
    if args.dry_run:
        print(json.dumps(dict(
            **meta, kind=record_kind, dry_run=True, steps=args.steps,
            signed_weight_shape=[len(masses)],
            **({"evaluator": "nonsingular_inverse_only", "pf_zero_fallback": False} if explicit else {}),
            signed_channels_shape=[len(masses), 3, 3, 2],
        ), sort_keys=True))
        return
    rng = np.random.default_rng(seed)
    geo = geometry(side)
    measurement = measure
    if args.all_origins:
        from spatial_ward import measure_spatial_average
        measurement = measure_spatial_average
        assert origins == tuple(map(int, np.flatnonzero(geo[0][:, 0] == 0)))
    u = initial(side, rng, hot=bool(seed % 2))
    for _ in range(args.warmup):
        sweep(u, geo, args.beta, rng)
    if explicit:
        current = explicit_or_stop(u, geo, masses, origins, measurement, seed=seed, step=0, proposal="initial")
    else:
        current = observation(u, geo, masses, origins, measurement)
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
            if explicit:
                trial = explicit_or_stop(candidate, geo, masses, origins, measurement, seed=seed, step=step, proposal=proposal)
            else:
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
                kind=record_kind,
                step=step,
                proposal=proposal,
                accepted=bool(accept),
                log_envelope=current[0],
                wilson_price=current[2],
                trial_residual=trial[3],
                **pack_signed_marks(current[1], len(masses)),
                **({"pf_orientation": current[4]} if explicit else {}),
            )
        )


if __name__ == "__main__":
    main()
