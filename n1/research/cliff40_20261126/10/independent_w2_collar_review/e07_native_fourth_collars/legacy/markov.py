"""Metropolis correction to the absolute Majorana probability, with signed insertions."""

import json
import os
import time
import zlib
import numpy as np
from wilson_gauge import geometry, initial, sweep
from ward_sample import measure


def emit(record):
    raw = json.dumps(record, separators=(",", ":"), allow_nan=False).encode()
    os.write(1, raw + b" " + str(zlib.crc32(raw)).encode() + b"\n")


def main():
    rank = int(os.environ.get("SLURM_PROCID", 0))
    seed = int(os.environ["WARD_SEED"]) + rank
    rng = np.random.default_rng(seed)
    geo = geometry(6)
    # Consecutive seeds cover both initial states at each inverse coupling.
    hot = bool(seed % 2)
    beta = (4, 8)[(seed // 2) % 2]
    base_mass = -1 / 5184
    if os.environ.get("WARD_MASS_SCAN") == "yes":
        scaled_mass = (None, -2, -3, -4)[(seed // 4) % 4]
        if scaled_mass is not None:
            base_mass = scaled_mass / beta
    targeted_mass = os.environ.get("WARD_SCALED_MASS")
    if targeted_mass is not None:
        if beta != 8 or targeted_mass not in ("-5", "-6", "-7"):
            raise ValueError("The extended scan uses beta=8 and beta*m in {-5,-6,-7}")
        base_mass = int(targeted_mass) / beta
    masses = (base_mass - 1 / 5184, base_mass + 1 / 5184)
    sources = int(os.environ.get("WARD_SOURCES", "1"))
    if sources not in (1, 4):
        raise ValueError("Use one or four spatial origins")
    points = ((0,0,0,0), (0,0,3,3), (0,3,0,3), (0,3,3,0))
    origins = tuple(int(np.ravel_multi_index(x, (6,)*4)) for x in points[:sources])
    job = os.environ.get("SLURM_JOB_ID", "local")
    u = initial(6, rng, hot)
    begin = time.monotonic()
    warmup = int(os.environ["WARD_WARM"])
    for _ in range(warmup):
        sweep(u, geo, beta, rng)
    current = measure(u, geo, base_mass, origins)

    def header(k):
        return dict(
            job=job,
            seed=seed,
            hot=hot,
            beta=beta,
            N=6,
            t=2,
            step=k,
            pure_sweeps=warmup,
            source_sites=origins,
            wall_seconds=round(time.monotonic() - begin, 4),
        )

    record = header(0)
    record.update(kind="start", base=current)
    emit(record)
    stride = int(os.environ["WARD_STRIDE"])
    accepted = negative = 0
    signed_channels = np.zeros((3, 3, 2))
    max_residual = 0.0
    min_pivot = float("inf")
    for k in range(1, int(os.environ["WARD_STEPS"]) + 1):
        candidate = u.copy()
        fraction = float(os.environ["WARD_FRACTION"])
        sweep(candidate, geo, beta, rng, fraction)
        trial = measure(candidate, geo, base_mass, origins)
        delta = trial["log_abs_pf"] - current["log_abs_pf"]
        accept = np.log(rng.random()) < delta
        if accept:
            u, current = candidate, trial
        accepted += int(accept)
        negative += int(current["sign"] < 0)
        signed_channels += current["sign"] * np.asarray(current["channels"])
        max_residual = max(max_residual, trial["source_residual"])
        min_pivot = min(min_pivot, trial["minimum_abs_pivot"])
        if k % stride == 0:
            endpoints = [measure(u, geo, m, origins) for m in masses]
            if any(e["m"] == 0 and e["sign"] != 1 for e in endpoints):
                raise ArithmeticError("Mass-zero orientation failure")
            record = header(k)
            record.update(
                kind="batch",
                fraction=fraction,
                batch_size=stride,
                accepted=accepted,
                negative_base_states=negative,
                sum_signed_base_channels=signed_channels.tolist(),
                maximum_trial_residual=max_residual,
                minimum_trial_pivot=min_pivot,
                base=current,
                endpoints=endpoints,
            )
            emit(record)
            accepted = negative = 0
            signed_channels.fill(0.0)
            max_residual = 0.0
            min_pivot = float("inf")


if __name__ == "__main__":
    main()
