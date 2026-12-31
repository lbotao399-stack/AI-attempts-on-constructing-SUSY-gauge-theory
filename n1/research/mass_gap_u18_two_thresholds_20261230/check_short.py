"""Rational interval checks for the one-list magnetic criterion.

The test uses s = log 2. Even the ceiling deciding the list length
is enclosed by rational arithmetic. These are synthetic signed densities.
"""

from fractions import Fraction as Q
from math import factorial
from itertools import product


def require(test, case):
    if not test:
        raise ValueError(f"single-list regression in {case}")


def enclosure(x, m):
    require(0 <= x < m+1, "geometric remainder range")
    a = Q(1)
    p = Q(0)
    for j in range(m):
        p += a
        a *= x / (j+1)
    return p, p + a/(1-x/(m+1))


def length(width, variation, floor):
    lo, hi = enclosure(2*width, 96)
    z = 1 + 2*variation/floor
    m = 0
    while 2**m < z*hi:
        m += 1
    require(m == 0 or 2**(m-1) < z*lo, "ambiguous degree")
    return m


def check(size, beta, z, w, b):
    volume = 6*size**4
    r = Q(volume, 57600)
    c = volume-r
    # Both ends, an interior value and deliberately unsupported links.
    action = [c-r, c+r, c+r/3, -volume, Q(0)]
    require(all(x >= 0 for x in z) and sum(z) > 0 and b > 0, "reference mass")
    sign = 1 if beta >= 0 else -1
    a = [max(-r, min(r, t-c)) for t in action]
    for i, t in enumerate(action):
        if w[i] or z[i]:
            require(t == c + a[i], "clipping a nonzero density")
    xs = [abs(beta)*(r+sign*u) for u in a]
    L = 2*abs(beta)*r
    require(all(0 <= x <= L for x in xs), "width")
    d = [u-b*v for u, v in zip(w, z)]
    V = sum(map(abs, d))
    A = b*sum(z)
    m = length(L, V, A)
    q = sum(Q(abs(beta)**j, factorial(j)) *
            sum((r+sign*x)**j * y for x, y in zip(a, d)) for j in range(m))
    low = high = base = 0
    for x, y, v in zip(xs, d, z):
        l, u = enclosure(x, 92)
        low += min(l*y, u*y)
        high += max(l*y, u*y)
        base += l*v
    require(q-A/2 <= low <= high <= q+A/2, "absolute error budget")
    if q >= A/2:
        require(low >= 0, "false positive")
    if low >= b*base:
        require(q >= A/2, "missed strong margin")
    return m, q >= A/2


if __name__ == "__main__":
    z = (Q(3), Q(1), Q(1, 2), 0, 0)
    total = 0
    accepted = 0
    for size, beta, pair, b in product(
            (1, 2), (-600, -37, 0, 17, 600),
            ((Q(36, 5), -1), (-7, 1), (0, 0), (Q(1, 17), Q(1, 17)), (10**16, -10**16)),
            (Q(1, 2000), Q(1, 11), Q(3))):
        m, ok = check(size, beta, z, (*pair, Q(1, 31), 0, 0), b)
        total += 1
        accepted += int(ok)
    # The zero-excess, zero-tilt case has an exactly empty list.
    require(check(2, 0, z, z, Q(1)) == (0, False), "zero length")
    # A nonzero density off the collar makes the narrowing unsound.
    try:
        check(2, 600, z, (-7, 1, 0, 0, 1), Q(1, 100))
    except ValueError as exc:
        require("clipping" in str(exc), "wrong control")
    else:
        raise ValueError("missed support violation")
    require(0 < accepted < total, "trivial acceptance")
    print(f"PASS {total} rational magnetic checks ({accepted} accepted), empty list and support control")
