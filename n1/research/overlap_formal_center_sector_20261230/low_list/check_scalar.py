"""Rational stress tests for (6), (8), (12)–(15). No lattice probability sampled."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from sympy import Poly, symbols, expand

if not __debug__:
    raise RuntimeError("Assertions required")


def multiply(p, q):
    c = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            c[i+j] += a*b
    return c


def polynomial(factors):
    p = [Q(1)]
    for f in factors:
        p = multiply(p, f)
    return p


def square_round(p):
    even = [(-1)**i*c for i, c in enumerate(p[0::2])]
    odd = [(-1)**i*c for i, c in enumerate(p[1::2])]
    out = [Q(0)] * len(p)
    for k, row in enumerate([even, odd]):
        if not row:
            continue
        for j, c in enumerate(multiply(row, row)):
            out[k+j] += c
    return out


def cleared(c, K):
    out = [Q(0)] * (K+1)
    for i, a in enumerate(c):
        for j, b in enumerate(c):
            if a*b:
                assert (i+j) % 2 == 0
                u = (i+j)//2
                for r in range(u, K+1):
                    out[r] += a*b*comb(K-u, r-u)
    return out


def thresholds(K):
    # Squared thresholds throughout, including the 5/2 power.
    for x in [Q(1, 7), Q(1, 2), Q(5, 4)]:
        yield [x*x / j**5 for j in range(1, K+1)], False, x
        yield [(x*x * (j-1)**(2*j-2)/(4*j**(2*j)))**2 for j in range(1, K+1)], True, x


def test():
    spectra = checks = rounds = 0
    for l in range(5):
        for values in combinations_with_replacement([Q(1, 4), Q(1, 2), Q(3, 4)], l):
            for s, units in product(range(5), range(3)):
                spectra += 1
                u = [Q(0)]*s + [t*t for t in values for _ in range(2)] + [Q(1)]*units
                K = len(u)
                c = polynomial([[0, 1]]*s + [[v*v, 0, 1-v*v] for v in values])
                D = cleared(c, K)
                assert min(c) >= 0 and sum(c) == 1 and all(a == 0 for a in c[:s]) and c[s] > 0
                assert D == polynomial([[a, 1] for a in u])
                assert D[s] == c[s]**2
                if s in (0, 1):
                    for k in range(K-s+1):
                        assert D[s+k] >= comb(K-s, k)*c[s]**2
                q = 1
                while 4**q < K:
                    q *= 2
                    D = square_round(D)
                    assert D == polynomial([[a**q, 1] for a in u])
                    assert min(D) >= 0 and D[s] == c[s]**(2*q)
                    rounds += 1
                for T, old, x in thresholds(K):
                    assert T == sorted(T, reverse=True)
                    C = prod(max(t, v) for t, v in zip(T, u))
                    C2 = prod(max(4*t, v) for t, v in zip(T, u))
                    cuts = []
                    A = 0
                    for r in range(K+1):
                        B, H = prod(T[:r]), prod(u[r:])
                        assert B == ((x/(2*r))**(4*r) if r else 1) if old else B == x**(2*r)/factorial(r)**5
                        assert H**q <= D[r] <= comb(K, r)*H**q
                        assert D[r] <= (4**r * H)**q
                        cuts.append(B*H)
                        A += B**q * D[r]
                        checks += 1
                    assert C == max(cuts)
                    assert C**q <= A <= (K+1)*C2**q
    print("Rational paired lists", spectra, "Graeffe rounds", rounds, "threshold/rank checks", checks)


def symbolic():
    X, m, u, v, w = symbols("X m u v w")
    for s in range(4):
        p = m**s * prod(z+(1-z)*m**2 for z in [u, v, w])
        K = s+6+2
        raw = Poly(p*p, m)
        assert all(i % 2 == 0 for (i,), _ in raw.terms())
        D = expand(sum(a*X**(i//2)*(1+X)**(K-i//2) for (i,), a in raw.terms()))
        slots = [0]*s+[u, u, v, v, w, w, 1, 1]
        for q in [1, 2, 4, 8]:
            assert expand(D-prod(z**q+X for z in slots)) == 0
            if q < 8:
                terms = Poly(D, X).terms()
                E, O = [sum(a*(-X)**(i//2) for (i,), a in terms if i % 2 == h) for h in [0, 1]]
                D = expand(E**2+X*O**2)
    print("Symbolic polynomial identities for 4 kernel counts, 3 independent squared heights, q=1,2,4,8")


def exponents():
    L, b, t = Q(1,12), Q(1,48), Q(-1,10)
    rho, delta = -L/2, Q(-1,60)
    assert 4*b == L and b+t < rho and b+5*L/2-Q(1,2) < rho
    assert -Q(1,2)-4*t < rho and b-Q(1,4) < rho
    assert 2*rho+Q(1,40) == -Q(7,120)
    assert 2*rho-2*delta == -Q(1,20)
    assert -1-4*Q(5,2) == -11
    for r in range(129):
        assert factorial(2*r)**5 >= factorial(r)**10
    for h in (0,1):
        k = h+1
        assert 2*k-(h+k) == 1
    print("Exact cutoff powers and factorial checks through r=128 pass")


if __name__ == "__main__":
    test()
    exponents()
    symbolic()
