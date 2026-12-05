"""Exact controls for the geometric bounds and a noncommuting strip with center flux."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def multiply(left, right):
    s, x, y, z = left
    t, u, v, w = right
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v,
            s*v-x*w+y*t+z*u, s*w+x*v-y*u+z*t)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def negate(q):
    return tuple(-x for x in q)


def rotation(axis, parameter):
    values = [F(0)] * 4
    values[0] = (1-parameter**2)/(1+parameter**2)
    values[1+axis] = 2*parameter/(1+parameter**2)
    return tuple(values)


def face(row):
    return multiply(multiply(row[0], row[1]), multiply(inverse(row[2]), inverse(row[3])))


def bounds():
    initial = F(1, 60)
    stretch = F(1001, 1000)
    max_defect = F(1, 48)
    assert stretch**2*(1-max_defect**2/4) >= 1
    assert 2*stretch**2*F(5, 4)**2 < F(13, 4)
    assert (4*stretch*max_defect)**2 < 1-30*max_defect
    assert 5184*60*10*initial/4**12 < F(1, 100)
    pairs = list(combinations(range(4), 2))
    for order in permutations(range(4)):
        defects = dict.fromkeys(pairs, initial)
        for direction in order:
            for ij in pairs:
                if direction in ij:
                    defects[ij] *= F(17, 50)
                else:
                    defects[ij] += F(13, 4)*initial**2
            assert max(defects.values()) <= F(5, 4)*initial
        assert max(defects.values()) < initial/4
    print("24 directional orders, 6 orientations, donor gap and 12-round threshold: exact")


def strip():
    # Lifts of four child geodesics with distinct rotation axes. Choose a
    # cubed endpoint so every third root along the geodesic is rational.
    step = [rotation(j, F(1, 10000)) for j in (0, 1, 2, 0)]
    row = [rotation(j, F(i+1, 8000)) for i, j in enumerate((1, 2, 0, 2))]
    assert multiply(step[0], step[1]) != multiply(step[1], step[0])
    for signs in product((1, -1), repeat=4):
        rows = [row]
        for _ in range(3):
            rows.append([multiply(u, v) for u, v in zip(step, rows[-1])])
        rows[-1] = [v if sign == 1 else negate(v) for v, sign in zip(rows[-1], signs)]
        for k in range(3):
            for j in range(4):
                q = multiply(rows[k+1][j], inverse(rows[k][j]))
                wanted = -1 if k == 2 and signs[j] < 0 else 1
                assert q == (step[j] if wanted == 1 else negate(step[j]))
        for k in range(4):
            q = face(rows[k])
            assert sum(x*x for x in q) == 1
            assert (q[0] > 0) == (k < 3 or prod(signs) > 0)
            # SU(2) half-angle -> represented SO(3) chord squared
            assert 4*(1-q[0]**2) < F(1, 60)**2
    print("16 center assignments on a noncommuting strip, mixed and transverse lifts: exact")


if __name__ == "__main__":
    bounds()
    strip()
