#!/usr/bin/env python3
"""Exact finite controls for gap_{separated_descent,curl_locality,sector}_dec27.md.

Run with python3 -I -B -W error. No symbolic or numerical package is required.
The checks concern source pins and finite algebra, never analytic hypotheses.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path


PINS = {
    "antiperiodic_common_dec25": "7b906167516995dad0b39bbe0d74309ae5ea4eb4",
    "chiral_ring_relation_dec27": "4629843c811d36c8e112872260f01e1b62331204",
    "curl_identity_dec27": "f37f07a161c5b09b9a96e44e9a544a7c2a681d17",
    "forward_cone_dec26": "d62c681a43badce702f3eccd0bf1cf00f0b3b70a",
    "schedule_expansion_dec27": "d30933e9051322c756825cefb24e514532ac7276",
    "schedule_expansion_operators_dec27": "f372b94642123f4cdaf66743b9c0386515359e29",
    "schedule_operators_dec26": "5fdc4007b02847b5bae766d53876d553a19fee4e",
    "schedule_sectors_dec26": "6796a9758621aeedf3eb7ae0f3dc992f681d19de",
    "schedule_symmetry_dec26": "3d37f7dc1b91786a7556e9a66f32785911267f97",
    "stress_generators_dec26": "fab02bb6850cad013f7e8b148a10a9d72a59de5b",
    "supercharge_algebra_dec25": "5d6e73239bb2937d3225e85794f27910c7446791",
    # The selected e=0 theorem uses the cutoff-first correction in #2889.
    "vacuum_energy_zero_dec26": "9add3260ec356234e2830f08dcce1a0f779e7396",
    "vacuum_pressure_common_zeros": "10fcddb9b5d765c1300fd2f470cf86b93bdba150",
}
COUNT = Counter()


def check(group, claim):
    if not claim:
        raise AssertionError(group)
    COUNT[group] += 1


def pins():
    directory = Path(__file__).resolve().parent.parent / "overlap_adjoint_20261205"
    for name, expected in PINS.items():
        stem = name if name == "vacuum_pressure_common_zeros" else f"overlap_{name}"
        data = (directory / f"{stem}.md").read_bytes()
        header = b"blob %d\0" % len(data)
        check("source blobs", sha1(header + data).hexdigest() == expected)


def rank(rows):
    pivots = {}
    for row in rows:
        a = list(map(F, row))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                pivots[i] = [x / a[i] for x in a]
                break
            a = [x - a[i] * y for x, y in zip(a, pivots[i])]
    return len(pivots)


# Gaussian integers. Keep real and imaginary parts separate even in elimination.
Z, ONE, I = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def conj(x):
    return x[0], -x[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def dot(x, y):
    return add(mul(x[0], y[0]), mul(x[1], y[1]))


def realify(rows):
    for row in rows:
        a, b = map(list, zip(*row))
        yield a + [-x for x in b]
        yield b + a


def circle(g, k, number):
    # For G = ((1,g),(-g*,1)), w = G sigma_3 G*.  Common scale drops out.
    a, b = k
    rows = []
    rays = set()
    for phase in (ONE, I, neg(ONE), neg(I), (3, 4), (4, -3), (-4, 3)):
        scale = 1 if max(map(abs, phase)) == 1 else 5
        z = (add((scale, 0), mul(g, phase)),
             add(mul(neg(conj(g)), (scale, 0)), phase))
        u = tuple(map(conj, z))
        n2 = mul(g, conj(g))[0]
        w = (((1 - n2, 0), mul((-2, 0), g)),
             (mul((-2, 0), conj(g)), (n2 - 1, 0)))
        check("null circle", dot(u, tuple(dot(r, z) for r in w)) == Z)
        kz = (mul((a, 0), z[0]), mul((b, 0), z[1]))
        value = dot(u, kz)
        if value == Z:
            continue
        check("distinct rays", all(mul(x, z[1]) != mul(y, z[0]) for x, y in rays))
        rays.add(z)
        mon = (mul(z[0], z[0]), mul(z[0], z[1]), mul(z[1], z[1]))
        row = [mul(v, t) for v in u for t in mon] + [Z] * 8
        row[6+2*number:8+2*number] = [neg(mul(value, x)) for x in z]
        rows.append(row)
        if len(rows) == 4:
            break
    check("four samples", len(rows) == 4)
    return rows


def angular():
    for a, b in ((1, 1), (3, 1), (1, -1), (2, -3), (1, 0), (0, -1)):
        rows = []
        for j, g in enumerate(((1, 0), (0, 1), (1, 1), (2, -1))):
            rows.extend(circle(g, (a, b), j))
        # det(kz,A(z)) as a binary cubic, including singular k.
        curl = [[Z] * 14 for _ in range(4)]
        for i in range(3):
            curl[i][3+i] = (a, 0)
            curl[i+1][i] = (-b, 0)
        check("joint kernel", rank(realify(rows)) == 2 * (14 - 2))
        check("curl recovery", rank(realify(rows + curl)) == 24)
        check("light cone rank", rank(realify(curl)) == (8 if a*b else 6))
        # The two common gradients are in the kernel, not just two arbitrary vectors.
        for i in range(2):
            for row in rows + curl:
                total = add(mul(row[i], (a, 0)), mul(row[4+i], (b, 0)))
                for j in range(4):
                    total = add(total, row[6+2*j+i])
                check("gradient", total == Z)
        wrong = [[Z] * 14]
        wrong[0][0 if a else 4] = ONE
        check("gradient contamination", rank(realify(rows + wrong)) > 24)
        check("lost circles", rank(realify(rows[:4])) < 24)


def hooks():
    # Two null covectors on complementary coordinate planes.
    # Wedge components 13,14,23,24 have star partners -24,23,14,-13.
    for sign in (-1, 1):
        f = (ONE, mul(I, (sign, 0)), I, (-sign, 0))
        star = (neg(f[3]), f[2], f[1], neg(f[0]))
        check("dual eigenvalue", star == tuple(mul((sign, 0), x) for x in f))
        for varsigma in (-1, 1):
            first = -sign * varsigma * F(1, 2)
            mixed = first - F(varsigma, 4)*sign
            projected = -2*sign*F(3*varsigma, 8)
            check("hook", mixed == projected == -F(3*sign*varsigma, 4))
            check("factor of two", mixed != projected/2)
    # Wick rotation of *dR on the full oriented bivector basis.
    # Minkowski indices (0,1,2,3) go to Euclidean (4,1,2,3).
    phase = (neg(I), ONE, ONE, ONE)
    metric = (1, -1, -1, -1)
    for i, j, k, l in permutations(range(4)):
        lhs = neg(mul(phase[i], phase[j]))  # odd permutation of orientation
        rhs = mul(mul(I, (metric[k]*metric[l], 0)), mul(phase[k], phase[l]))
        check("Wick star", lhs == rhs)


def jets():
    # Cubic symbols test all third-order jets. Four values on each axis
    # suffice for coordinatewise degree at most three. Use 2*C throughout.
    axis = range(4)
    g = (1, -1, -1, -1)
    fail = False
    for p in product(range(4), repeat=4):
        raised = [x * s for x, s in zip(p, g)]
        for r in axis:
            b = [[p[i]*(j == r) - p[j]*(i == r) for j in axis] for i in axis]
            w = [sum(raised[i]*b[i][j] for i in axis) for j in axis]
            c = {(i, j, l): 3*p[l]*b[i][j] - (i == l)*g[i]*w[j]
                 + (j == l)*g[j]*w[i] for i, j, l in product(axis, repeat=3)}
            check("divergence w", sum(raised[i]*w[i] for i in axis) == 0)
            for j in axis:
                check("hook trace", sum(g[i]*c[i,j,i] for i in axis) == 0)
            for i, j, l in combinations(axis, 3):
                check("three-form", c[i,j,l] + c[j,l,i] + c[l,i,j] == 0)
            for j, l in product(axis, repeat=2):
                first = sum(raised[i]*c[i,j,l] for i in axis)
                last = sum(raised[i]*c[j,l,i] for i in axis)
                check("first divergence", first == 2*p[l]*w[j])
                check("last divergence", last == 2*(p[j]*w[l]-p[l]*w[j]))
                fail |= last != 2*(p[j]*w[l]+p[l]*w[j])
    check("symmetric mutation", fail)
    # Above the step, d(x^2 a / 6) has derivative (g_ik a_j - g_jk a_i)/3.
    for r in axis:
        db = {(i, j, k): F((i == k)*g[i]*(j == r) - (j == k)*g[j]*(i == r), 3)
              for i, j, k in product(axis, repeat=3)}
        w = [sum(g[i]*db[i,j,i] for i in axis) for j in axis]
        check("step plateau", w == [int(j == r) for j in axis])
        for i, j, k in product(axis, repeat=3):
            check("compact time", 3*db[i,j,k] == (i == k)*g[i]*w[j] - (j == k)*g[j]*w[i])


def powers():
    half = F(1, 2)
    check("large-end scales", (4+1-3-2, 4+1-2*F(5, 2), F(9, 2)-F(5, 2)-2) == (0, 0, 0))
    # Ordered powers of E,L,s,r in the M_r term before and after the final charge.
    for initial, expected in (
            ((3, 3-half, half, -1), (F(9, 2), 3, F(3, 2), -1)),
            ((3, half, 2+half, -1), (F(9, 2), 1, F(7, 2), -1))):
        check("shell powers", tuple(x+y for x, y in zip(initial, (1+half, half, 1, 0))) == expected)
        check("stress energy", expected[0] + half == 5)
    exponent = (1+half)/(2+half)
    check("bootstrap strictly superlinear", 2*exponent == F(6, 5))
    check("iteration L", 4*exponent - 12*(2*exponent-1) == 0)
    check("iteration n", 8*exponent - 25*(2*exponent-1) == -F(1, 5))
    check("borderline fails", 8*exponent - 24*(2*exponent-1) == 0)
    for n in range(64):
        e_n = (1+F(1, 2**n))/2
        e_next = (1+F(1, 2**(n+1)))/2
        check("intermediate separation", 4**n*(e_n-e_next) == F(2**n, 4))
        check("final threshold", e_next > half > F(1, 4))
    for n in (56, 57, 100):
        check("iteration tail", (4-n)*exponent+12 == F(72-3*n, 5) < 0)
        check("iteration tail", (8-n)*exponent+25 == F(149-3*n, 5) < 0)


if __name__ == "__main__":
    for test in (pins, angular, hooks, jets, powers):
        test()
    print(f"{sum(COUNT.values())} exact finite controls passed across {len(COUNT)} groups")
    print("No test of the continuum estimates, nonvanishing or physical gap.")
