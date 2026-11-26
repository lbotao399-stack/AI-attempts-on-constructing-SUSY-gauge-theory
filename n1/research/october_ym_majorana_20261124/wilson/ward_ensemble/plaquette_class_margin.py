"""Check stability of the finite full-probe determinants under the October class likelihood."""
import argparse
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path

from analyze_bounded_ward import read_chains

# Upper endpoint proved by ../../october/check_ward_class_quadrature.py at z=183/50, n=2.
TWO_FIELD_THRESHOLD = Fraction(2781, 10**8)


def replay(path, *, all_origins=False, end=None):
    chains, digest = read_chains(path, all_origins=all_origins)
    common = min(len(rows)-1 for rows in chains.values())
    end = common - common % 2 if end is None else end
    if end <= 0 or end > common or end % 2:
        raise ValueError("Choose a common positive even number of proposals")
    raw = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("Checkpoint changed during replay")
    marks = {seed: [] for seed in chains}
    for line in raw.splitlines():
        row = json.loads(line.rsplit(b" ", 1)[0], parse_float=Decimal)
        if 1 <= row["step"] <= end:
            # Central mass, full clover probe, (chi,T,S) and both spin projections.
            channels = row["signed_channels"][1][2]
            marks[row["seed"]].append([Fraction(v) for pair in channels for v in pair])
    scale = math.lcm(*(v.denominator for chain in marks.values() for row in chain for v in row))
    exact = {seed: [[v.numerator*(scale//v.denominator) for v in row] for row in chain]
             for seed, chain in marks.items()}
    def symmetric_product(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return a*h - b*g + e*d - f*c

    results = []
    for first in (819000, 819002):
        for start, stop in ((0, end//2), (end//2, end)):
            for name, offset in (("denominator", 0), ("numerator", 2)):
                total = variation = 0
                cold = [x[offset:offset+4] for x in exact[first][start:stop]]
                hot = [x[offset:offset+4] for x in exact[first+1][start:stop]]
                for x in cold:
                    for y in hot:
                        # Symmetrize the independent thermal replicas before taking absolute value.
                        mark = symmetric_product(x, y)
                        total += mark
                        variation += abs(mark)
                margin = Fraction(total, variation) if variation else None
                sign = 0 if margin is None or abs(margin) <= TWO_FIELD_THRESHOLD else (1 if margin > 0 else -1)
                # Bilinearity encloses the determinant for any convex mixture of both clouds.
                combined = cold+hot
                pair_extremes = [min(symmetric_product(x,y) for x in combined for y in combined),
                                 max(symmetric_product(x,y) for x in combined for y in combined)]
                diagonal = [symmetric_product(x,x) for x in combined]
                witnesses = [diagonal.index(min(diagonal)), diagonal.index(max(diagonal))]
                def as_mark(v):
                    return str(Fraction(v, 2*scale**2))
                results.append(dict(mass=chains[first][0]["masses"][1], steps=[start+1,stop],
                                    determinant=name, independent_chain_pairs=(stop-start)**2,
                                    all_pair_enclosure=list(map(as_mark, pair_extremes)),
                                    single_field_extremes=[as_mark(min(diagonal)), as_mark(max(diagonal))],
                                    witness_seed_step=[[first+i//(stop-start), start+1+i%(stop-start)] for i in witnesses],
                                    feature_coordinate_suprema=[str(Fraction(max(abs(x[j]) for x in combined),scale))
                                                               for j in range(4)],
                                    twice_scaled_sum=str(total), twice_scaled_variation=str(variation),
                                    signed_over_absolute=str(margin) if margin is not None else None,
                                    sign_for_all_admissible_class_likelihoods=sign))
    return dict(raw_sha256=digest, job=chains[819000][0]["job"], decimal_scale=str(scale),
                threshold_upper=str(TWO_FIELD_THRESHOLD), groups=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--end", type=int)
    parser.add_argument("--all-origins", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(args.checkpoint, all_origins=args.all_origins, end=args.end), indent=2))
