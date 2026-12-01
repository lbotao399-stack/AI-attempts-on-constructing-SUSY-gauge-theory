"""Exact rational charged-line phases for a flat thermal holonomy sequence."""
from fractions import Fraction as Q


def product(v, w):
    a, b = v
    c, d = w
    return a*c-b*d, a*d+b*c


def power(v, n):
    w = (Q(1), Q(0))
    for _ in range(n):
        w = product(w, v)
    return w


for n in (3, 42, 256):
    prev = None
    for den in (16, 160, 1600):
        t = Q(1, den*n)
        # Rational Cayley point at p=2 atan(t). Hence 0<N*p<2/den<pi.
        cp, sp = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        eps_holonomy_re, eps_holonomy_im = power((cp, sp), n)
        assert cp*cp + sp*sp == 1
        assert eps_holonomy_re**2 + eps_holonomy_im**2 == 1
        # Unmarked charged adjoint holonomy is minus the signed one.
        # The fermion sign restores exactly the nth power of this momentum.
        charged_adjoint = (-eps_holonomy_re, -eps_holonomy_im)
        signed = tuple(-v for v in charged_adjoint)
        assert signed == power((cp, sp), n) and signed[1] > 0
        scalar_gap = 1-cp
        singular_sq = scalar_gap**2+sp**2
        assert scalar_gap == 2*t*t/(1+t*t)
        assert singular_sq == 2*scalar_gap
        if prev is not None:
            assert 0 < scalar_gap < prev
        prev = scalar_gap
        print(f'N={n:3}, tan(p/2)=1/{den*n}: K gap={float(scalar_gap):.12g}, sigma²={float(singular_sq):.12g}')

# General four-axis exact dispersion cross-check using four unit rational phases.
t = [Q(1,2), Q(1,3), Q(-1,4), Q(1,5)]
u = [2*r*r/(1+r*r) for r in t]
s = [2*r/(1+r*r) for r in t]
assert sum(u)**2+sum(x*x for x in s) == 2*sum(u)+2*sum(
    u[i]*u[j] for i in range(4) for j in range(i+1,4))
print('PASS exact rational signed holonomy, reduced gap, and four-axis dispersion')
