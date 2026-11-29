"""Compare the absolute-Pfaffian negative sector in the two spatial-source ensembles."""
import argparse
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from analyze_bounded_ward import read_chains


def weights(path, *, all_origins):
    chains, digest = read_chains(path, all_origins=all_origins)
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Checkpoint changed during replay")
    weights_by_seed = {seed: [] for seed in chains}
    for line in data.splitlines():
        row = json.loads(line.rsplit(b" ", 1)[0], parse_float=Decimal)
        weights_by_seed[row["seed"]].append([Fraction(v) for v in row["signed_weight"]])
    return chains, weights_by_seed, digest


def replay(four_path, full_path, end=None):
    four, four_weights, four_digest = weights(four_path, all_origins=False)
    full, full_weights, full_digest = weights(full_path, all_origins=True)
    common = min(len(rows)-1 for ensemble in (four, full) for rows in ensemble.values())
    end = common - common % 2 if end is None else end
    if end <= 0 or end > common or end % 2:
        raise ValueError("Choose a positive even common window for the four matched starts")
    paired_paths = []
    for seed in four:
        if four[seed][0]["wilson_price"] != full[seed][0]["wilson_price"]:
            raise ValueError("The initial gauge actions differ")
        left, right = four_weights[seed][0], full_weights[seed][0]
        t_left, t_right = sum(map(abs, left)), sum(map(abs, right))
        if max(abs(a/t_left - b/t_right) for a,b in zip(left,right,strict=True)) > Fraction(1,10**12):
            raise ValueError("The mass weights at the paired start differ after cancelling the envelope")
        common_path = True
        same_fields = []
        different_decisions = []
        for step in range(end+1):
            left_row, right_row = four[seed][step], full[seed][step]
            if left_row["proposal"] != right_row["proposal"]:
                raise ValueError("The proposal-type streams differ for the same seed")
            if left_row["accepted"] != right_row["accepted"]:
                different_decisions.append(step)
                common_path = False
            elif left_row["proposal"] == "haar" and left_row["accepted"]:
                # Independent Haar proposals use the common random stream.
                common_path = True
            if common_path:
                if left_row["wilson_price"] != right_row["wilson_price"]:
                    raise ValueError("Matched paths have different gauge actions")
                same_fields.append(step)
        first = different_decisions[0] if different_decisions else None
        paired_paths.append(dict(seed=seed, last_common_prefix=end if first is None else first-1,
                                 first_different_decision=first, different_decisions=different_decisions,
                                 guaranteed_matching_rows=len(same_fields), compared_rows=end+1))
    groups = []
    for seed in (819000, 819002):
        masses = four[seed][0]["masses"]
        for start, stop in ((1, end//2), (end//2+1, end)):
            for i, mass in enumerate(masses):
                shares, counts = [], []
                for ensemble in (four_weights, full_weights):
                    for j in (seed, seed+1):
                        column = [row[i] for row in ensemble[j][start:stop+1]]
                        denominator = sum(map(abs, column))
                        if not denominator:
                            raise ValueError("The sampled absolute vacuum weight is zero")
                        counts.append(sum(v<0 for v in column))
                        shares.append(-sum(v for v in column if v<0) / denominator)
                groups.append(dict(center=masses[1], mass=mass, steps=[start,stop],
                                   negative_counts=counts, weighted_negative_fraction=list(map(str, shares)),
                                   least_common_absolute_error=str((max(shares)-min(shares))/2)))
    return dict(four_origin_sha256=four_digest, all_origin_sha256=full_digest,
                common_step=end, paired_paths=paired_paths, series=["four_cold","four_hot","all_cold","all_hot"], groups=groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("four_origin_checkpoint", type=Path)
    parser.add_argument("all_origin_checkpoint", type=Path)
    parser.add_argument("--end", type=int)
    args = parser.parse_args()
    print(json.dumps(replay(args.four_origin_checkpoint, args.all_origin_checkpoint, args.end), indent=2))
