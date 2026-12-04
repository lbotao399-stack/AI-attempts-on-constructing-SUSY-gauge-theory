"""Certify the six-row Haar test and product sampling moments on the saved fields."""

from fractions import Fraction
from math import ceil, floor, sqrt
from pathlib import Path
import runpy
import subprocess
import tempfile


recorded = runpy.run_path(str(Path(__file__).with_name("verify_ward_recorded_energy.py")))
SCALE = 10**18


def absolute(interval):
    lo, hi = interval
    return max(0, lo, -hi), max(-lo, hi)


def quotient(left, right):
    assert right[0] > 0
    corners = [Fraction(a, b) for a in left for b in right]
    return min(corners), max(corners)


def outward(interval, scale):
    return floor(interval[0] * scale), ceil(interval[1] * scale)


def optimal_interval(moduli, mass):
    # Floating point chooses a trial probability only. All bounds below it are rational.
    trial = [1.0/len(moduli)]*len(moduli)
    midpoint_squares = [[((lo+hi)/2)**2 for lo, hi in row] for row in moduli]
    for _ in range(50):
        update = [sqrt(sum(value/q for value, q in zip(row, trial))) for row in midpoint_squares]
        total = sum(update)
        trial = [v/total for v in update]
    weights = [max(1, round(v*10**10)) for v in trial]
    total = sum(weights)
    costs = []
    for side in range(2):
        costs.append([sum(Fraction(bounds[side]**2, w) for bounds, w in zip(row, weights))
                      for row in moduli])
    trial_cost = [total**2 * sum(v/w for v, w in zip(column, weights)) for column in costs]
    slope = 2*total**3 * max(v/w**2 for v, w in zip(costs[0], weights))
    # Supporting hyperplane of the convex lower objective on the probability simplex.
    return quotient((3*trial_cost[0]-slope, trial_cost[1]), (mass[0]**2, mass[1]**2))


def moments(rows, channel, supplier):
    # The integers enclose the archived physical pair readings in 10^-18 units.
    table = [[outward(supplier["paired"](x, y)[channel], SCALE) for y in rows]
             for x in rows]
    assert all(table[i][j] == table[j][i] for i in range(len(rows)) for j in range(i))
    moduli = [[absolute(entry) for entry in row] for row in table]
    masses = [tuple(map(sum, zip(*row))) for row in moduli]
    assert min(a for a, _ in masses) > 0
    mass = tuple(map(sum, zip(*masses)))
    signed = tuple(map(sum, zip(*(entry for row in table for entry in row))))
    signed_fraction = quotient(signed, mass)
    product = [Fraction(), Fraction()]
    uniform = [0, 0]
    for i, row in enumerate(moduli):
        for j, (lo, hi) in enumerate(row):
            product[0] += Fraction(lo**2, masses[i][1]*masses[j][1])
            product[1] += Fraction(hi**2, masses[i][0]*masses[j][0])
            uniform[0] += lo**2
            uniform[1] += hi**2
    uniform = quotient([len(rows)**2 * z for z in uniform], (mass[0]**2, mass[1]**2))
    assert 1 <= product[0] <= product[1] <= 4
    return tuple(outward(interval, 1000) for interval in (signed_fraction, product, optimal_interval(moduli, mass), uniform))


def separate(rows, coefficients):
    def lower(row):
        pairs = [interval for channel in row for interval in channel]
        return sum(k * interval[int(k < 0)] for k, interval in zip(coefficients, pairs, strict=True))
    return min(map(lower, rows)) * 10**9


def projected_origin(rows):
    # Five rows give a four-dimensional simplex; expand every determinant in
    # interval arithmetic before solving for its barycentric coordinates.
    from itertools import permutations
    indices = (2, 3, 16, 20, 22)
    columns = [[interval for channel in rows[i][1:] for interval in channel] for i in indices]
    minors = []
    for skip in range(5):
        keep = columns[:skip] + columns[skip+1:]
        lo = hi = 0
        for order in permutations(range(4)):
            inversions = sum(x > y for i, x in enumerate(order) for y in order[i+1:])
            lower = upper = (-1)**(skip + inversions)
            for i, j in enumerate(order):
                ends = [p*q for p in (lower, upper) for q in keep[i][j]]
                lower, upper = min(ends), max(ends)
            lo += lower
            hi += upper
        minors.append((lo, hi))
    if all(hi < 0 for _, hi in minors):
        minors = [(-hi, -lo) for lo, hi in minors]
    assert all(lo > 0 for lo, _ in minors)
    weights = [quotient(minor, tuple(map(sum, zip(*minors)))) for minor in minors]
    return [outward(weight, 1000) for weight in weights]


def main():
    root = Path(__file__).resolve().parents[3]
    with tempfile.TemporaryDirectory() as directory:
        for name in recorded["INPUTS"]:
            contents = subprocess.check_output(
                ["git", "show", recorded["PIN"]+":"+recorded["BASE"]+name], cwd=root)
            (Path(directory)/name).write_bytes(contents)
        supplier = runpy.run_path(str(Path(directory)/recorded["INPUTS"][0]))
        for period, count, coefficients in (
                (36, 8, (0,1,0,-5,0,-4)), (42, 1, (0,1,0,0,0,0)),
                (48, 2, (0,0,-1,0,0,0))):
            records = recorded["read_checkpoints"](supplier, period, count)
            rows = [r[1] for r in records]
            assert len({r[3] for r in records}) == len(rows) == {36:64,42:6,48:8}[period]
            assert all(energy + Fraction(1,10**6) < period**4/3 for energy, *_ in records)
            margin = separate(rows, coefficients)
            assert {36:8,42:306,48:253}[period] < margin < {36:9,42:307,48:254}[period]
            print(period, "separator lower bound x 10^9", floor(margin))
            if period == 36:
                print("projected zero simplex, weights x 1000", projected_origin(rows))
            expected = {
                36: (((-759,-758),(1049,1050),(1046,1047),(2822,2824)),
                     ((-761,-760),(1047,1048),(1045,1046),(3273,3274))),
                42: (((641,642),(1286,1287),(1281,1282),(1922,1924)),
                     ((790,791),(1173,1174),(1170,1171),(1887,1888))),
                48: (((997,998),(1186,1188),(1175,1177),(1535,1537)),
                     ((967,969),(1202,1204),(1191,1193),(2153,2155))),
            }
            for channel, name in enumerate(("numerator", "denominator")):
                result = moments(rows, channel, supplier)
                assert result == expected[period][channel]
                print(period, name, "signed/absolute, product, optimum, uniform x 1000", result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
