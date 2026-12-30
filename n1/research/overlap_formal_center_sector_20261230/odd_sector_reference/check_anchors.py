"""Finite odd-sector gauge checks. Angles use integer multiples of pi/D.

No spectral or integration estimate is inferred from these fixtures.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from json import dumps
from math import ceil


AXES = range(4)
PAIRS = tuple(combinations(AXES, 2))
BITS = tuple(product(range(2), repeat=4))


def pf(row):
    a, b, c, d, e, f = row
    return a*f - b*e + c*d


def lift(bits):
    # Integral lift of F/anchors section 2, in 12,13,14,23,24,34 order.
    a, b, c, d, e, f = bits
    row = (a, b if a*f else -b, -c if a*f != b*e else c, d, e, f)
    assert pf(row) == 1 and tuple(t % 2 for t in row) == bits
    m = [[0]*4 for _ in AXES]
    for (i, j), t in zip(PAIRS, row):
        m[i][j], m[j][i] = t, -t
    assert len({tuple(sum(x*y for x, y in zip(v, r)) % 2 for r in m)
                for v in BITS}) == 16
    # Twists.assignment. Each translated four-column sign minor is
    # invertible over F2, so the number of separating matches is odd.
    for j in range(5):
        cols = [tuple(r)+(0,) for r in m]
        options = permutations(k for k in range(5) if k != j)
        matches = sum(all((r[j]-r[k]) % 2 for r, k in zip(cols, p))
                      for p in options)
        assert matches % 2
    return m


def inc(x, i, n):
    return x[:i] + ((x[i]+1) % n,) + x[i+1:]


def hop(a, seam, d):
    # Q=diag(exp(-i*pi*a/d),exp(i*pi*a/d)). On E12, E21 and sigma3
    # conjugation gives the two phase differences and the zero weight.
    left, right = -a, a
    return left, right, left-right+d*seam, right-left+d*seam, d*seam


def check_links(bits, m, n, d, coords, phase, curl, period):
    # Test forward shifts and their inverse edges with the same AP signs.
    count = 0
    for x in product(coords, repeat=4):
        seams = [int(t == n-1) for t in x]
        at = [phase(x, i) for i in AXES]
        links = [hop(at[i], seams[i], d) for i in AXES]
        for (i, j), bit in zip(PAIRS, bits):
            b = bit * seams[i] * seams[j]
            u = hop(phase(inc(x, i, n), j), seams[j], d)
            v = hop(phase(inc(x, j, n), i), seams[i], d)
            p = tuple(a+c-e-f for a, c, e, f in zip(links[i], u, v, links[j]))
            t = curl(x, i, j)
            assert (p[1]+b*d-t) % (2*d) == 0
            raw = t-b*m[i][j]*d
            assert p == (-raw, raw, -2*raw, 2*raw, 0)
            assert (p[2]+2*t) % (2*d) == (p[3]-2*t) % (2*d) == 0
            count += 1
        # One complete cycle per sampled transverse triple.
        for i in AXES:
            if x[i]:
                continue
            z, a, s = x, 0, 0
            for _ in range(n):
                a += phase(z, i)
                s += int(z[i] == n-1)
                z = inc(z, i, n)
            assert z == x and s == 1
            if period is not None:
                assert a == period(x, i)
            _, _, plus, minus, neutral = hop(a, s, d)
            assert neutral == d and (plus+minus) % (2*d) == 0
    return count


def uniform(bits, m, n, shifts):
    # alpha_i/(2*pi) = shifts[i]/n. Zero and nonzero flat offsets.
    def phase(x, i):
        return (shifts[i] + sum(m[j][i]*x[j] for j in range(i))
                - (x[i] == n-1)*n*sum(m[i][j]*x[j] for j in range(i+1, 4)))

    def period(x, i):
        return n*(shifts[i]+sum(m[j][i]*x[j] for j in AXES))

    def curl(x, i, j):
        return m[i][j]

    return check_links(bits, m, n, n*n, (0, 1, n-2, n-1), phase, curl, period)


def sharp_sheet(bits):
    # Flip one bit complementary to a 1. Search the even flat seams
    # in the quaternion group modulo its center, coded 1,I,J,K.
    e = next(i for i in range(6) if bits[5-i])
    target = tuple(t ^ (i == e) for i, t in enumerate(bits))
    assert pf(target) % 2 == 0
    for q in product(range(4), repeat=4):
        row = tuple(int(0 != q[i] != q[j] != 0) for i, j in PAIRS)
        if row == target:
            break
    else:
        raise AssertionError("missing seam tuple")
    for c in BITS:
        for t, (i, j) in enumerate(PAIRS):
            mismatch = (row[t] ^ bits[t])*c[i]*c[j]
            assert mismatch == (t == e)*c[i]*c[j]
    # The sole mismatch is a double wrap. It contains n^2 faces.


def concentrated(n, positive):
    # Corrected angles measured in pi units. Threshold is zero or
    # pi/(8 n^2). A midpoint in both bump interiors certifies positivity.
    # 333/106 < pi < 355/113. The chord cap gives an angular upper
    # bound 2 asin(1/240) <= (1/120)/(1-1/240^2).
    lower, upper = Q(333, 106), Q(355, 113)
    assert upper/377 < Q(1, 120)
    cap = Q(1, 120)/(1-Q(1, 240)**2)/lower
    tau = Q(int(positive), 8*n*n)
    assert n*n*tau*upper < Q(2, 3)
    k = ceil((1-n*n*tau)/(cap-tau))
    assert (k-1)*cap+(n*n-k+1)*tau < 1
    bad = (1-(n*n-k)*tau)/k
    assert tau < bad <= Q(1, 377)
    d = k*tau.denominator
    assert (d*tau).denominator == (d*bad).denominator == 1
    t, h = int(d*tau), int(d*bad)
    wanted = [[h if a*n+b < k else t for b in range(n)] for a in range(n)]
    # Solve the periodic real curl equation. Remove one pi at the
    # outgoing double wrap. Accumulate each column, then close the seam.
    first = [[0]*n for _ in range(n)]
    second = [[0]*n for _ in range(n)]
    s = 0
    for b in range(n):
        first[-1][b] = -s
        col = 0
        for a in range(n):
            second[a][b] = col
            col += wanted[a][b]-d*(a == b == n-1)
        s += col
    assert s == 0
    count = 0
    for a, b in product(range(n), repeat=2):
        f = first[a][b]+second[(a+1) % n][b]-first[a][(b+1) % n]-second[a][b]
        assert f+d*(a == b == n-1) == wanted[a][b]
        count += int(wanted[a][b] > t)
    assert count == k
    return d, k, first, second, wanted


def superpose(bits, m, n, data):
    d, k, first, second, wanted = data

    def phase(x, i):
        return (sum(m[j][i]*second[x[j]][x[i]] for j in range(i))
                + sum(m[i][j]*first[x[i]][x[j]] for j in range(i+1, 4)))

    def curl(x, i, j):
        return m[i][j]*wanted[x[i]][x[j]]

    return check_links(bits, m, n, d, (0, 1, n-1), phase, curl, None)


def main():
    n = 32
    data = [concentrated(n, flag) for flag in (False, True)]
    classes = [b for b in product(range(2), repeat=6) if pf(b) % 2]
    assert len(classes) == 28
    faces = 0
    for bits in classes:
        m = lift(bits)
        sharp_sheet(bits)
        faces += uniform(bits, m, 4, (0, 0, 0, 0))
        faces += uniform(bits, m, n, (1, -2, 3, -4))
        for sheet in data:
            faces += superpose(bits, m, n, sheet)
    print(dumps(dict(classes=len(classes), corners=len(BITS), uniform_sides=[4, n],
                     sampled_faces=faces, concentrated_side=n,
                     k_zero=data[0][1], k_pi_over_8n2=data[1][1],
                     unrestricted_sheets=1), sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
