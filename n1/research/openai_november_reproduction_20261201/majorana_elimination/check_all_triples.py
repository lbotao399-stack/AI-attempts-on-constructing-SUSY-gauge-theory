"""Replay all rank-two three-row residual certificates at period 48."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import floor
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))

from check_compact_electric_holdout import read_orbits, readings
from check_winding_origins import add, determinant, times

triples = tuple(combinations(range(4), 3))


def magnitude_bounds(box):
    lo, hi = box
    return max(lo, -hi, 0), max(abs(lo), abs(hi))


def cell_bounds(orbits, sign, left, right):
    cold, hot = orbits[0, sign], orbits[1, sign]
    planes = {}
    for key in cold:
        lows, highs = zip(*(tuple((1-w)*a+w*b for a,b in zip(cold[key], hot[key], strict=True))
                            for w in (left, right)), strict=True)
        planes[key] = min(lows), max(highs)
    columns = tuple(a + b for a, b in zip(readings(planes, 'EB'), readings(planes, 'E'), strict=True))
    c, tau, s = columns
    minors = {(i, j): determinant((c[i], c[j]), (tau[i], tau[j]))
              for i, j in combinations(range(4), 2)}
    results = {}
    for i, j, k in triples:
        numerator = add(times(minors[i, j], s[k]),
                        add(times(determinant((tau[i], tau[j]), (s[i], s[j])), c[k]),
                            times(determinant((s[i], s[j]), (c[i], c[j])), tau[k])))
        denominator_upper = sum(magnitude_bounds(minors[u, v])[1]
                                for u, v in ((i, j), (i, k), (j, k)))
        if denominator_upper:
            results[i, j, k] = magnitude_bounds(numerator)[0] / denominator_upper
    return results


def verify(orbits):
    base = {-1: 1960, 1: 2158}
    certified = {-1: 2760, 1: 2689}
    for sign in (-1, 1):
        worst = None
        for cell in range(2000):
            bounds = cell_bounds(orbits, sign, Fraction(cell, 2000), Fraction(cell+1, 2000))
            assert bounds, (sign, cell, 'all minor denominators vanish')
            triple, bound = max(bounds.items(), key=lambda item: item[1])
            candidate = (bound, cell, triple)
            worst = candidate if worst is None or candidate < worst else worst
        bound, cell, triple = worst
        scaled = bound*10**12
        print(sign, 'floor times 10^12', floor(scaled), 'cell', cell, 'triple', triple,
              'baseline floor', base[sign], 'scaled display', float(scaled), flush=True)
        assert floor(scaled) == certified[sign]
        assert scaled > certified[sign] > base[sign]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir', type=Path, required=True, help='directory containing the three hash-pinned orbit inputs')
    args = parser.parse_args()
    verify(read_orbits(args.source_dir.resolve()))
