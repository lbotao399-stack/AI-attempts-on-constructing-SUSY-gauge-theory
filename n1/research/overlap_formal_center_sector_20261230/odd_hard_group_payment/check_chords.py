"""Exact odd-lift, assignment and p=3/2 incidence checks."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter

planes = list(combinations(range(4), 2))


def lift(bits):
    a, b, c, d, e, f = bits
    if (a*f+b*e+c*d) % 2 == 0:
        return None
    b *= 1 if a*f else -1
    c *= -1 if a*f != abs(b)*e else 1
    assert a*f-b*e+c*d == 1
    return dict(zip(planes, [a, b, c, d, e, f]))


def curl(n):
    # All active faces of the periodic Cartan construction. For one elementary
    # plane use the two angle coefficients, in pi/n^2 units. Spectators cancel.
    count = 0
    for x, y in product(range(n), repeat=2):
        def u(z, w):
            return -n*w*(z == n-1)
        raw = u(x, y)+(x+1) % n - u(x, (y+1) % n)-x
        assert raw+(x == y == n-1)*n*n == 1
        count += 1
    return count


def chord(n):
    # Classical rational bounds for pi, and h-h^3/6 <= sin h <= h.
    l, u = F(103993, 33102*2*n*n), F(355, 113*2*n*n)
    return 2*(l-u**3/6), 2*u


def cartan(n, L):
    # Strict interior of bump convolution via face midpoint, for both sides.
    small, big = chord(n), chord(L*n)
    assert small[1]/2 < F(1, 240) and big[1]/2 < F(1, 240)
    assert F(1, (n*L)**2) < big[0] < small[0]
    checks = 0
    for bits in product((0, 1), repeat=6):
        K = lift(bits)
        if K is None:
            continue
        for exponent in [1, F(3, 2), 2]:
            # Squared bounds avoid fractional powers. Compare sum r'^p /
            # sum r^p across the two sides for uniform Cartan curvature.
            a, b = sum(bits)*n**4, sum(bits)*(n*L)**4
            p = int(2*exponent)
            lo = F(a, b)**2*(small[0]/big[1])**p
            hi = F(a, b)**2*(small[1]/big[0])**p
            scale = F(L)**(2*p-8)
            assert F(99999, 100000)*scale < lo < scale < hi < F(100001, 100000)*scale
            assert a**2*small[0]**p >= F(2*n*n)**p / F(6*n**4)**(p-2)
            # Quarter-incidence assignment over all vertices, all planes.
            assert n**4 * sum(4*abs(K[i]) for i in planes) == 4*a
            checks += 1
    return checks


def eligibility():
    # Every assigned vertex has a witness but not necessarily THIS face
    # until its own small/large partition is explicitly retained.
    ok = counter = 0
    for assignment in product(range(3), repeat=4):
        # 0 absent K, 1 negative test in K, 2 assigned in K
        for witnesses in product((0, 1), repeat=4):
            for own in (0, 1):
                other = all(s != 2 or w or own for s, w in zip(assignment, witnesses))
                if not other:
                    continue
                if not own and all(s == 2 for s in assignment):
                    counter += 1
                # Face r>t. The small partition is zero, an uncovered q
                # is zero, and a negative test is zero.
                if own and all(s != 0 and s != 1 for s in assignment):
                    assert sum(s == 2 for s in assignment) == 4
                    ok += 1
    assert (ok, counter) == (16, 1)
    return [ok, counter]


def boxes(L):
    # Overlapping periodic boxes in four dimensions. Sampling positive
    # rational square inputs makes the 3/2 powers exact integers.
    # Use a 3^4 coarse grid, all boxes of width 2L, reuse 2^4.
    side = 3*L
    A = {x: 1+sum((i+1)*c for i, c in enumerate(x)) % 7
         for x in product(range(side), repeat=4)}
    used = Counter()
    lhs = 0
    for y in product(range(3), repeat=4):
        B = [tuple((L*z+u) % side for z, u in zip(y, d))
             for d in product(range(2*L), repeat=4)]
        used.update(B)
        sq = sum(A[x]**2 for x in B)
        cb = sum(A[x]**3 for x in B)
        assert sq**3 <= len(B)*cb**2
        # The Jensen bound on (L^-2 sum a^2)^(3/2) is 4/L sum a^3.
        lhs += F(4, L)*cb
    assert set(used.values()) == {16} and set(used) == set(A)
    assert lhs == F(64, L)*sum(a**3 for a in A.values())
    return len(used)


if __name__ == "__main__":
    assert __debug__
    data = dict(faces=sum(curl(n) for n in (96, 288)),
                cartan=cartan(96, 3)+cartan(96, 9), assignments=eligibility(),
                columns=boxes(3))
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))
