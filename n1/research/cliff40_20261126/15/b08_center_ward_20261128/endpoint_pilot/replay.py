"""Exact cross-chain determinants for equal windows of the endpoint pilot."""
import argparse
import gzip
import hashlib
import json
import math
import zlib
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

MASSES = ("-1/2592", "0", "1/2592")


def read_archive(path):
    chains = defaultdict(dict)
    vacuum = [Counter() for _ in MASSES]
    pilots = 0
    max_residual = 0.0
    seen = set()
    with gzip.open(path, "rb") as stream:
        for line in stream:
            raw, crc = line.rstrip(b"\n").rsplit(b" ", 1)
            if zlib.crc32(raw) != int(crc):
                raise ValueError("Source record CRC mismatch")
            row = json.loads(raw)
            seed, step = row["seed"], row["step"]
            assert (seed, step) not in seen
            seen.add((seed, step))
            assert tuple(row["masses"]) == MASSES
            assert row["side"] == 6 and row["spatial_origins"] == 216
            assert abs(row["beta"] - 4 * math.log(36)) < 1e-13
            assert 0 <= row["trial_residual"] < 1e-8
            max_residual = max(max_residual, row["trial_residual"])
            if row["pure_sweeps"] == 12:
                pilots += 1
                continue
            assert row["pure_sweeps"] == 96
            chains[seed][step] = [block[2] for block in row["signed_channels"]]
            if step:
                for counts, value in zip(vacuum, row["signed_weight"], strict=True):
                    counts["negative" if value < 0 else "positive" if value > 0 else "zero"] += 1
    for chain in chains.values():
        assert set(chain) == set(range(len(chain)))
    return chains, pilots, vacuum, max_residual


def product(left, right):
    # Six channels in the sampler's order chi1, chi2, T1, T2, S1, S2.
    return (left[0] * right[3] - left[1] * right[2],
            left[5] * right[2] - left[4] * right[3])


def group_values(left, right, same_group):
    left_total = tuple(map(sum, zip(*left, strict=True)))
    right_total = tuple(map(sum, zip(*right, strict=True)))
    totals = product(left_total, right_total)
    count = len(left) * len(right)
    if same_group:
        diagonal = [product(row, row) for row in left]
        totals = [v - sum(d) for v, d in zip(totals, zip(*diagonal, strict=True), strict=True)]
        count -= len(left)
    return [total / count for total in totals]


def window(chains, start, end, mass):
    groups = [[], []]
    for seed, chain in sorted(chains.items()):
        marks = [[Fraction(value) for pair in chain[step][mass] for value in pair]
                 for step in range(start, end + 1)]
        groups[seed % 2].append([sum(column) / len(marks) for column in zip(*marks, strict=True)])
    blocks = [group_values(groups[i], groups[j], i == j) for i, j in ((0, 0), (0, 1), (1, 0), (1, 1))]
    return dict(steps=[start, end], mass=MASSES[mass],
                denominator_and_numerator_by_CC_CH_HC_HH=[[str(v) for v in block] for block in blocks],
                equal_start_mixture=[str(sum(column) / 4) for column in zip(*blocks, strict=True)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    args = parser.parse_args()
    chains, pilots, vacuum, residual = read_archive(args.rows)
    min_step = min(len(chain) - 1 for chain in chains.values())
    windows = []
    for start, end in ((1, 16), (17, 32), (33, 64), (65, 128), (129, 256), (257, 512)):
        if end <= min_step:
            windows.extend(window(chains, start, end, m) for m in range(len(MASSES)))
    with args.rows.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    result = dict(sha256=digest,
                  pilot_rows=pilots, production_chains=len(chains),
                  cold=sum(seed % 2 == 0 for seed in chains), hot=sum(seed % 2 != 0 for seed in chains),
                  production_steps=sum(len(chain) - 1 for chain in chains.values()),
                  common_last_step=min_step, max_trial_residual=residual,
                  vacuum_pfaffian_signs_by_mass=vacuum, windows=windows)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
