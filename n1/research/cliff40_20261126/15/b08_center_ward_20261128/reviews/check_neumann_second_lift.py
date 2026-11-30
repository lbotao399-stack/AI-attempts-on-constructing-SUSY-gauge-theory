"""Independently check the Neumann fixture and Schur floors using exact integers."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import lzma


def quaternion_product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def hurwitz_rotation(numerator):
    """Build rotation columns by q e_j q* for q = numerator/2."""
    conjugate = (numerator[0], *(-v for v in numerator[1:]))
    columns = []
    for axis in range(3):
        basis = (0, *(int(i == axis) for i in range(3)))
        rotated = quaternion_product(quaternion_product(numerator, basis), conjugate)
        assert rotated[0] == 0 and all(v % 4 == 0 for v in rotated[1:])
        columns.append(tuple(v//4 for v in rotated[1:]))
    return list(zip(*columns))


def twice_box(side, rotations):
    order = 3*side**3
    matrix = [[0]*order for _ in range(order)]
    for coordinates in product(range(side), repeat=3):
        index = sum(coordinate*side**axis for axis, coordinate in enumerate(coordinates))
        for axis, coordinate in enumerate(coordinates):
            if coordinate+1 == side:
                continue
            neighbor = index+side**axis
            for color in range(3):
                left = 3*index+color
                matrix[left][left] += 1
                matrix[3*neighbor+color][3*neighbor+color] += 1
                for other in range(3):
                    right = 3*neighbor+other
                    matrix[left][right] = matrix[right][left] = -rotations[axis][color][other]
    return matrix


def leading_minor_sign(matrix, trial):
    """Return the sign of the first nonpositive leading minor, or +1."""
    a, b = trial.numerator, trial.denominator
    rows = [[b*value - 2*a*(i == j) for j, value in enumerate(row)]
            for i, row in enumerate(matrix)]
    previous = 1
    for k in range(len(rows)):
        pivot = rows[k][k]
        if pivot <= 0:
            return -1 if pivot < 0 else 0
        for i in range(k+1, len(rows)):
            for j in range(k+1, i+1):
                numerator = pivot*rows[i][j]-rows[i][k]*rows[k][j]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                rows[i][j] = rows[j][i] = quotient
        previous = pivot
    return 1


def main():
    identity = [[int(i == j) for j in range(3)] for i in range(3)]
    flat = twice_box(3, [identity]*3)
    for row in flat:
        assert all(sum(row[c::3]) == 0 for c in range(3))
    rotations = [hurwitz_rotation(q) for q in
                 [(1, -1, 1, 1), (1, 1, -1, 1), (1, 1, 1, -1)]]
    assert [tuple(r[i][(i+1) % 3] for i in range(3)) for r in rotations] == [
        (-1, 1, -1), (-1, -1, 1), (1, -1, -1)]
    matrix = twice_box(3, rotations)
    assert leading_minor_sign(matrix, Fraction(512005, 10**6)) == 1
    assert leading_minor_sign(matrix, Fraction(512006, 10**6)) == -1
    print("Flat constants and the strict Hurwitz 3-cube bracket passed.")

    archive = Path(__file__).resolve().parents[1]/"physical_period"/"neumann_fields.xz"
    groups = lzma.decompress(archive.read_bytes()).decode("ascii").split("boxes ")[1:]
    by_side = {36: 4, 45: 5, 54: 6, 72: 4}
    expected = [[3361, 4503, 2211, 3361, 2211, 3361, 2211, 3361],
                [6759, 8982, 8982, 13327, 8982, 13327, 4503, 6759]]
    expected.append([2211, 2211, 2211, 3361, 2211, 2211, 2211, 2211])
    cycle_endpoints = [
        [40518, 45031, 33585, 43997, 32752, 42154, 26107, 36089],
        [74749, 89820, 89820, 133271, 89820, 173774, 61065, 87575],
        [39572, 42440, 33096, 34868, 31646, 32112, 25955, 28413],
    ]
    records = {}
    for stage, values in enumerate(expected):
        for i, lower in enumerate(values):
            n, hot = tuple(by_side)[i//2], i % 2
            sweeps, side = (48 if stage == 2 else 8), (by_side[n] if stage == 1 else 3)
            seed = (16000320 if n == 36 and sweeps == 8 else 30000000+100*n)+hot
            records[n, seed, hot, sweeps, side] = lower, cycle_endpoints[stage][i]
    checked = set()
    for group in groups:
        header, *rows = group.splitlines()
        n, seed, hot, sweeps, side, boxes = map(int, header.split())
        key = n, seed, hot, sweeps, side
        if key not in records:
            continue
        assert key not in checked
        checked.add(key)
        assert boxes == n*(n//side)**3 and len(rows) == n
        floors = []
        for t, line in enumerate(rows):
            kind, recorded_time, worst, shift, endpoint = line.split()
            assert kind == "slice_floor" and t == int(recorded_time) == int(worst) % n
            assert 0 <= int(worst) < boxes
            floor = Fraction.from_float(float.fromhex(endpoint))
            assert 0 < floor <= Fraction(int(shift), 1024)
            floors.append(floor)
        h = min(floors)-Fraction(1, 2592)
        lifted = 3*h/(1+h)
        assert lifted > Fraction(1, 72)
        raw_endpoint, cycle_endpoint = records[key]
        assert 100000*lifted//1 == raw_endpoint

        # Dense fraction-free elimination checks the periodic time matrix
        # independently of the sparse cyclic determinant recurrence.
        scale = 10**12
        cycle = [[0]*n for _ in range(n)]
        for t, floor in enumerate(floors):
            cycle[t][t] = 2*(scale + int(scale*floor))
            cycle[t][(t+1) % n] = cycle[(t+1) % n][t] = -scale
        for end, expected_sign in ((cycle_endpoint, 1), (cycle_endpoint+1, -1)):
            target = Fraction(end, 10**6)
            trial = scale*(Fraction(1, 2592) + target/(3-target))
            assert leading_minor_sign(cycle, trial) == expected_sign

    assert checked == records.keys()
    print("All 1,242 dyadic slice floors and 24 raw and temporal second-lift bounds passed.")


if __name__ == "__main__":
    main()
