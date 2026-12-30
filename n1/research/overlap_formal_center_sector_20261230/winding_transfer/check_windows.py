"""Exact local versus global calculations. Toy matrices, not lattice bounds."""
from itertools import combinations, product
from fractions import Fraction as Q
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions required")


def row_data(n, sign):
    # 2I plus cyclic first-difference energy, seam character sign
    diff = s.eye(n)
    for i in range(n):
        diff[i, (i+1) % n] = -1 if i < n-1 else -sign
    return diff, 2*s.eye(n) + diff.T * diff


def precision():
    for n in [7, 8, 10]:
        all_mats = [row_data(n, sign) for sign in [1, -1]]
        (_, a), (_, b) = all_mats
        assert a.det() != b.det()
        # Across the seam, rotated *principal* window matches, even
        # for a compression with a hole. A global inverse does not.
        for window in [[n-2, n-1, 0, 1], [n-2, 0, 1]]:
            frame = s.diag(*[1 if j < n//2 else -1 for j in window])
            ca, cb = [m.extract(window, window) for m in [a, b]]
            assert ca == frame * cb * frame
            assert ca.inv() == frame * cb.inv() * frame
            assert a.inv().extract(window, window) != frame * b.inv().extract(window, window) * frame
            assert ca.inv() != a.inv().extract(window, window)
            for diff, m in all_mats:
                rows = [i for i in range(n) if i in window and (i+1) % n in window]
                cut = diff.extract(rows, window)
                assert 2*s.eye(len(window)) + cut.T*cut != m.extract(window,window)
        # Certificate that traces of purely local walks agree and first
        # winding trace does not. Resolvent identity includes both factors.
        aa, bb = s.eye(n), s.eye(n)
        for k in range(n+1):
            assert (aa.trace() == bb.trace()) == (k < n)
            aa, bb = aa*a, bb*b
        z = s.Rational(5,3)
        ra, rb = [(z*s.eye(n)+m).inv() for m in [a,b]]
        assert rb-ra == rb*(a-b)*ra
        # Verify ordered inverse and marginal distinction for a deliberately
        # noncommuting cut approximation.
        c = s.diag(*[s.Rational(1,4+i) for i in range(n)])
        c[0,1] = c[1,0] = s.Rational(1,100)
        err = a*c-s.eye(n)
        assert a*c != c*a
        assert (s.eye(n)+err).inv()*a == c.inv()
        assert a*(s.eye(n)+err).inv() != c.inv()
        assert 1/c[0,0] != c.inv()[0,0]
    print('window, crossing, inverse order, marginal, trace and resolvent checks n=7,8,10')


def flags():
    # All assignments of n=8 sites to no flag or one of two disjoint
    # labels, halos radius 1. Also check all stronger tests E subset D.
    n = 8
    def halo(a):
        return {(x+j) % n for x in a for j in [-1,0,1]}
    def closure(a, x):
        r = {x}
        while True:
            t = a & halo(r)
            if r == t:
                return r
            r = t
    count = 0
    for word in product(range(3), repeat=n):
        a, b = [{i for i,v in enumerate(word) if v == j} for j in [1,2]]
        if halo(a) & halo(b):
            continue
        d = a | b
        for k in range(1,len(d)+1):
            for subset in combinations(d,k):
                e = set(subset)
                for x in e:
                    assert closure(e, x) == closure(e & (a if x in a else b), x)
                    count += 1
    # Without the halo, the adjacent labels would miss each other.
    assert closure({0,1},0) != closure({0},0)
    print('exact refined flag components',count,'and adjacent no-halo failure')


def signed_reset():
    # f and its variation on old domain, enlarged response on Y,
    # paired wave copies on old and enlarged domains.
    f,r,h,c,z,l,q,S,beta,ug,uf = s.symbols("f r h c z l q S beta ug uf")
    for old, new in [(1,1),(1,0),(0,0)]:
        target = -(beta+ug)*S + old*(f+r)
        common = c + old*(f-c-h) - (1-old)*c
        masked = new*h + (old-new)*h
        wave = old*z - new*z
        full = -(beta+ug+uf-l+q)*S + (uf-l+q)*S
        full += common + masked + old*r + wave - (old-new)*z
        assert s.expand(full-target) == 0
        if old and not new:
            assert s.expand(full-(old-new)*h-target) == -h
        if not old:
            assert s.expand(full+(1-old)*c-target) == c
    # Independent disjoint product moment vs pointwise product.
    vals = list(product((-1,1), repeat=2))
    assert sum(x*y for x,y in vals) == sum(x for x,_ in vals) == 0
    assert all(x*y != 0 for x,y in vals)
    print('signed reset all nested masks, endpoint discrepancy and covariance checks')


def induction():
    checks = 0
    for L, b0, gap, steps in product([9,27], [2,5], [1,3,6], range(6)):
        K = 2**(2*gap-1)
        n = 96*b0*gap
        b = b0
        data = []
        for j in range(steps+1):
            m = n//(96*b)
            data.append((Q(1,1+j),m))
            n,b = n*L, 2*b
        # Work on the scaled load. Truncate only the *test range*,
        # using a constant offset gap worst-case majorant thereafter.
        value = Q(1)
        for j in reversed(range(steps)):
            w0,m0 = data[j]
            w1,m1 = data[j+1]
            assert m1 >= 2*m0 >= m0+gap
            lam = Q(K,2**(2*min(100,m1-m0)))*w1/w0
            value = 1 + lam*value
            assert value <= 2 - Q(1,2**(steps-j))
            checks += 1
    print('guarded startup and downward induction comparisons',checks)


if __name__ == '__main__':
    precision()
    flags()
    signed_reset()
    induction()
