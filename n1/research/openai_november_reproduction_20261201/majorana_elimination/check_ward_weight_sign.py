"""Certify signs for all bounded reweightings of the archived lower-endpoint histories."""

from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_rhmc_ward_start_mixtures import expand_runs, mean_rows, measurements, paired


def scaled_matrix(rows, column, orientation):
    # The additive margin includes any normalized law in each original
    # source-time ball of radius 2^-100 (the six-row tube calculation).
    safety = F(1, 1024)
    matrix = []
    for left in rows:
        line = []
        for right in rows:
            bounds = sorted(orientation * 10**18 * k for k in paired(left, right)[column])
            line.append((bounds[0] - safety, bounds[1] + safety))
        matrix.append(line)
    return matrix


def quadratic(matrix, weights, side):
    return sum(x*y*matrix[i][j][side] for i, x in enumerate(weights) for j, y in enumerate(weights))


def worst_upper(matrix, ratio, distinguished):
    size = len(matrix)
    tangent = [ratio if i == distinguished else F(1) for i in range(size)]
    def vertex_bound(vertex):
        value = quadratic(matrix, vertex, 1)
        # Positive diagonal terms use their secant on [1,ratio].
        # At the vertices this equals the original quadratic term.
        for i in range(size):
            if matrix[i][i][1] < 0:
                value -= matrix[i][i][1] * (vertex[i] - tangent[i])**2
        return value
    return max((vertex_bound(vertex), vertex) for vertex in product((F(1), ratio), repeat=size))


def root_denominator(matrix, lower, upper, distinguished):
    lo = hi = F(0)
    for i, row in enumerate(matrix):
        for j, bounds in enumerate(row):
            power = int(i == distinguished) + int(j == distinguished)
            products = [bound * ratio**power for bound in bounds for ratio in (lower, upper)]
            lo += min(products)
            hi += max(products)
    normalized = [v / (len(matrix)-1 + ratio)**2 for v in (lo, hi) for ratio in (lower, upper)]
    return floor(min(normalized)), ceil(max(normalized))


def check_full_seed_hull(seeds):
    numerator = scaled_matrix(seeds, 0, 1)
    denominator = scaled_matrix(seeds, 1, 1)
    inverse = {}
    for i, row in enumerate(numerator):
        for j, p in enumerate(row):
            assert p[0] > 2058
            inverse[i, j] = [v/u for v in denominator[i][j] for u in p]
    for index, bounds in inverse.items():
        if index != (0, 0):
            assert min(bounds) > max(inverse[0, 0])
        if index != (1, 1):
            assert max(bounds) < min(inverse[1, 1])
    for index, target in (((0, 0), (-64003, -63059)), ((1, 1), (209635, 209671))):
        bounds = [10**6/v for v in inverse[index]]
        assert (floor(min(bounds)), ceil(max(bounds))) == target
    assert 48*F(63059, 10**6) > 3

    # Scale rows by 10^9. Include the chord-ball error on each row entry.
    entry_error = F(10**9, 2**74)
    frobenius = []
    for seed in seeds:
        squared_bounds = []
        for column in seed[1:]:
            for lo, hi in column:
                lo, hi = 10**9*lo - entry_error, 10**9*hi + entry_error
                smallest = 0 if lo <= 0 <= hi else min(lo**2, hi**2)
                squared_bounds.append((smallest, max(lo**2, hi**2)))
        frobenius.append(tuple(sum(b[side] for b in squared_bounds) for side in (0, 1)))
    assert all(hi < 816**2 for lo, hi in frobenius)
    low, high = F(323, 100), F(329, 100)
    assert 2*high**2 < frobenius[0][0]
    assert numerator[0][0][0]**2 > low**2 * (frobenius[0][1] - low**2)
    assert numerator[0][0][1]**2 < high**2 * (frobenius[0][0] - high**2)
    assert high < 4 and all(numerator[i][j][0] > 4*816 for i, j in inverse if (i, j) != (0, 0))
    print("N=48: exact inverse-ratio extrema at seeds 0 and 1, 48*|P/D| > 3; "
          "nearest singular matrix distance in (3.23,3.29) times 10^-9.")


def check(period, size, checkpoints, distinguished, lower, upper, denominator_bounds):
    histories = [measurements(run, period, size)[0] for run in expand_runs() if run["period"] == period]
    seeds = [mean_rows(one) for one in histories]
    if checkpoints:
        check_full_seed_hull(seeds)
    rows = [v for one in histories for v in one] if checkpoints else seeds
    adverse = scaled_matrix(rows, 0, 1 if period == 36 else -1)
    lo, hi = F(lower), F(upper)
    upper_box, maximizing_vertex = worst_upper(adverse, lo, distinguished)
    lower_vertex = tuple(hi if i == distinguished else F(1) for i in range(len(rows)))
    flip = quadratic(adverse, lower_vertex, 0)
    assert upper_box < 0 < flip
    assert maximizing_vertex == tuple(lo if i == distinguished else F(1) for i in range(len(rows)))
    # Along this vertex family the unnormalized quadratic has positive slope
    # throughout the zero bracket since its derivative is affine.
    for k in (lo, hi):
        weights = [k if i == distinguished else F(1) for i in range(len(rows))]
        assert sum(w*adverse[distinguished][i][0] for i, w in enumerate(weights)) > 0
    actual = root_denominator(scaled_matrix(rows, 1, 1), lo, hi, distinguished)
    assert actual == denominator_bounds
    print(f"N={period}: {2**len(rows)} vertices, robust to {lo}, reversed at {hi}; "
          f"upper/lower adverse margins {ceil(upper_box)}, {floor(flip)}; root denominator {actual}")


if __name__ == "__main__":
    eta = F(1, 2**100)
    singular_floor = F(1, 105)
    error = 4*eta*(576/(singular_floor-8*eta)
                   +1152/(singular_floor*(singular_floor-8*eta))+576/singular_floor)
    assert error < F(1, 2**74)
    assert (4*error+2*error**2) * 10**18 < F(1, 1024)
    check(36, 8, False, 4, "9.14690", "9.14738", (504270, 505191))
    check(42, 1, False, 3, "3.29182", "3.29217", (1036201, 1036719))
    check(48, 2, True, 1, "174.68", "175.43", (-55407, -54331))
