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
    job = os.environ.get("SLURM_JOB_ID", "local")
    u = initial(6, rng, hot)
    begin = time.monotonic()
    warmup = int(os.environ["WARD_WARM"])
    for _ in range(warmup):
        sweep(u, geo, beta, rng)
    current = measure(u, geo, -1 / 5184)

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
        trial = measure(candidate, geo, -1 / 5184)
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
            endpoints = [measure(u, geo, -1 / 2592), measure(u, geo, 0.0)]
            if endpoints[1]["sign"] != 1:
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
