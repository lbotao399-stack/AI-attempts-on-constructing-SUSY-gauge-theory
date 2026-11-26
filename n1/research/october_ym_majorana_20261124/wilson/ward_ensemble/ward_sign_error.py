"""Determine which stationary Ward signs are compatible with two finite-chain channel means."""
import argparse
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path

from analyze_bounded_ward import read_chains


def determinant_range(first, second, radius):
    """Range on the intersection of the two entrywise error boxes and the mark bounds."""
    axes = []
    for a, b in zip(first, second, strict=True):
        low = max(-1, max(a, b) - radius)
        high = min(1, min(a, b) + radius)
        if low > high:
            raise ValueError("Empty common channel interval")
        axes.append((low, high))
    vertices = [a*d - b*c for a, b, c, d in product(*axes)]
    return min(vertices), max(vertices)


def sign_margin(first, second):
    required = max(abs(a-b) for a, b in zip(first, second, strict=True)) / 2
    low, high = determinant_range(first, second, required)
    sign = 1 if low > 0 else -1 if high < 0 else 0
    left = right = required
    if sign:
        right = Fraction(2)
        for _ in range(48):
            middle = (left + right) / 2
            lower, upper = determinant_range(first, second, middle)
            if lower > 0 or upper < 0:
                left = middle
            else:
                right = middle
        assert right - left <= Fraction(1, 2**47)
    return dict(minimum_common_error=str(required),
                determinant_range_at_minimum=[str(low), str(high)],
                guaranteed_sign_at_minimum=sign,
                first_error_permitting_zero=[str(left), str(right)])


def replay(path, *, all_origins=False):
    chains, digest = read_chains(path, all_origins=all_origins)
    end = min(len(records)-1 for records in chains.values())
    if end <= 0 or end % 2:
        raise ValueError("The common checkpoint must end on two complete equal windows")
    raw = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("Checkpoint changed after validation")
    exact = {seed: [] for seed in chains}
    for line in raw.splitlines():
        row = json.loads(line.rsplit(b" ", 1)[0], parse_float=Decimal)
        exact[row["seed"]].append(row["signed_channels"])
    results = []
    for seed in (819000, 819002):
        masses = chains[seed][0]["masses"]
        for start, stop in ((0, end//2), (end//2, end)):
            for mi, mass in enumerate(masses):
                for pi, probe in enumerate(("electric", "magnetic", "full")):
                    means = []
                    for s in (seed, seed+1):
                        values = [row[mi][pi] for row in exact[s][start+1:stop+1]]
                        means.append([[sum(Fraction(v[channel][spin]) for v in values) / (stop-start)
                                       for spin in range(2)] for channel in range(3)])
                    # Columns (chi,T) and (T,S) give the published determinant signs.
                    for name, (a, b) in (("denominator", (0, 1)), ("numerator", (1, 2))):
                        first, second = (rows[a] + rows[b] for rows in means)
                        results.append(dict(center=masses[1], mass=mass, probe=probe,
                                            steps=[start+1, stop], determinant=name,
                                            **sign_margin(first, second)))
    return dict(raw_sha256=digest, common_step=end, groups=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--all-origins", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(args.checkpoint, all_origins=args.all_origins), indent=2))
