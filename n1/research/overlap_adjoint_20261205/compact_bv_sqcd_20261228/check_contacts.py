"""Rigorous nearest-neighbor bound and independent finite overlap checks.

The certificate uses integer intervals, including the 32^8 quadrature
reduced by reflections, permutations and a separated geometric series.
The final dense finite-difference check uses NumPy and is diagnostic only.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial, isqrt, prod
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
G, CH, C = run_path(str(HERE.parent / "check_ward_mass_response.py"))["donor_spin"]()
OP = run_path(str(HERE / "overlap.py"))
ONE = sp.eye(4)
D = 1 << 60
N = 32
LENGTH = 12


class Box:
    """Endpoints are integers in units 1/D. All rounding is outward."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError("empty interval")
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if isinstance(b, int):
            return Box(self.lo + b*D, self.hi + b*D)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            if b < 0:
                return (-self)*(-b)
            return Box(self.lo*b, self.hi*b)
        w = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(min(w)//D, -((-max(w))//D))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, int):
            if b <= 0:
                raise ValueError("positive divisor required")
            return Box(self.lo//b, -((-self.hi)//b))
        if b.lo <= 0:
            raise ValueError("positive interval divisor required")
        return self * Box(D*D//b.hi, -((-D*D)//b.lo))

    def sqrt(self):
        return Box(isqrt(self.lo*D), isqrt(self.hi*D)+1)


ZERO = Box(0, 0)
UNIT = Box(D, D)


@cache
def cosine(j):
    if j == 0:
        return UNIT
    if j == N//4:
        return ZERO
    if N//4 < j <= N//2:
        return -cosine(N//2-j)
    if j < 0 or j > N//2:
        raise ValueError(j)
    return ((1+cosine(2*j))/2).sqrt()


@cache
def moments():
    # For each degree collect 4 scalar Fourier entries, 4 W entries,
    # 3 nonzero sine entries (displacements 1, 2, and 1+1).
    rows = [[ZERO]*11 for _ in range(LENGTH)]
    count = 0
    for js in combinations_with_replacement(range(N//2+1), 4):
        number = (factorial(4)//prod(factorial(k) for k in Counter(js).values())
                  * 2**sum(j not in (0, N//2) for j in js))
        count += number
        cs = [cosine(j) for j in js]
        c1, c2, c3 = sum(cs), sum(c*c for c in cs), sum(c*c*c for c in cs)
        w, ss = 3-c1, 4-c2
        omega = (w*w+ss).sqrt()
        t = (omega-3)/(omega+3)
        base = [UNIT, c1/4, c2/2-1, (c1*c1-c2)/12]
        sine = [ss/4, (c1-c3)/2, (ss*c1-c1+c3)/12]
        inv = UNIT/omega
        values = base + [x*w*inv for x in base] + [x*inv for x in sine]
        power = (1-t)*number
        for row in rows:
            for i, x in enumerate(values):
                row[i] = row[i] + x*power
            power = power*t
    if count != N**4:
        raise ValueError("hypercubic multiplicity")
    return tuple(tuple(x/count for x in row) for row in rows)


def entries(row, r):
    nz = [i for i, x in enumerate(r) if x != 0]
    key = {(): 0, (1,): 1, (2,): 2, (1, 1): 3}[tuple(abs(r[i]) for i in nz)]
    # The returned coefficients multiply I, gamma_1,...,gamma_4 in
    # CH * E[exp(i p.r) f_n(p) H(p)/omega(p)].
    return row[key], (row[4+key],) + tuple(
        -int(sp.sign(r[i]))*row[7+key] if i in nz else ZERO for i in range(4))


@cache
def multipliers(mu, sign):
    # Exact real multipliers on the requested component. The other
    # 3 permutations in the orbit follow by Majorana symmetry.
    p = (G[mu]+sign*ONE)/2

    def select(x):
        value = 2*sp.re(G[mu][1, 2]*(C*x)[0, 2])
        if not value.is_Integer:
            raise ValueError("a projector numerator was not integral")
        return int(value)

    basis = [ONE]+G
    return select(p), tuple((i, j, coef)
                            for i, a in enumerate(basis) for j, b in enumerate(basis)
                            if (coef := select(-a*CH*p*CH*b)) != 0)


def move(r, mu, step):
    return tuple(a+(step if j == mu else 0) for j, a in enumerate(r))


def certificate():
    approx = ZERO
    r, s = (-1, 0, 0, 0), (0, 0, 0, 0)
    if any(G[mu][1, 0] != 0 or (mu >= 2 and G[mu][1, 2] != 0)
           for mu in range(4)):
        raise ValueError("wrong spin reduction")
    for mu in (0, 1):
        for sr, ss, sign in ((0, -1, -1), (-1, 0, 1), (1, 0, -1), (0, 1, 1)):
            x, y = move(r, mu, sr), move(s, mu, ss)
            c, coefs = multipliers(mu, sign)
            for row in moments():
                f, a = entries(row, x)
                g, b = entries(row, tuple(-i for i in y))
                approx += c*(f*g) + sum(coef*(a[i]*b[j]) for i, j, coef in coefs)
    approx = -4*approx/24
    # Bound the 8 single-axis alias errors before approximating the
    # quadrature, then the geometric tail of the quadrature itself.
    rad = Fraction(15, 8)
    strip = (1+rad)*rad**2/(2*(2-rad))
    alias = 8*8*2*strip/(rad**N-1)
    tail = Fraction(4*2*4, 2*4**LENGTH)
    return Fraction(approx.lo, D)-alias-tail, Fraction(approx.hi, D)+alias+tail



def symbol(p, q, mu):
    """Exact color-stripped derivative including the adjacent placement.

    Entries of p and q give the two momenta in units pi/2.
    """
    def h(v):
        w = 3-sum(sp.cos(sp.pi*i/2) for i in v)
        s = [sp.sin(sp.pi*i/2) for i in v]
        return (CH*(w*ONE+sp.I*sum((a*g for a, g in zip(s, G)), sp.zeros(4))),
                sp.sqrt(w*w+sum(a*a for a in s)))
    left, x = h(p)
    right, y = h(q)
    b = CH*((G[mu]-ONE)*sp.I**q[mu]+(G[mu]+ONE)*sp.I**(-p[mu]))/2
    return (1+sp.I**(p[mu]-q[mu]))*(CH*(b-left*b*right/(x*y)))/(2*(x+y))


def ap_derivative(mu):
    """Full independent normalized AP transform from origin of the link."""
    momenta = np.pi/2*np.array(list(product((-1, 1), repeat=4)))
    points = np.array(list(product(range(2), repeat=4)))
    gamma = OP["GAMMA"]
    chi = OP["CHI"]
    basis = np.exp(1j*points@momenta.T)/4
    sy = np.sin(momenta)
    w = 3-np.sum(np.cos(momenta), axis=1)
    h = chi@(w[:, None, None]*np.eye(4)+1j*np.einsum("pj,jab->pab", sy, gamma))
    omega = np.sqrt(np.sum(sy**2, axis=1)+w**2)
    z = np.exp(1j*momenta[:, mu])
    b = chi@((gamma[mu]-np.eye(4))*z[None, :, None, None]
             +(gamma[mu]+np.eye(4))*z.conj()[:, None, None, None])/2
    r = h/omega[:, None, None]
    den = 2*(omega[:, None]+omega[None, :])
    deriv = (chi@(b-r[:, None]@b@r[None, :]))/den[..., None, None]
    deriv *= (1+z[:, None]*z.conj()[None, :])[..., None, None]
    return np.einsum("xp,pqij,yq->xiyj", basis, deriv/16, basis.conj()).reshape(64, 64)


class Contacts(unittest.TestCase):
    def test_certificate(self):
        lo, hi = certificate()
        self.assertGreater(lo, Fraction(-273773, 1000000))
        self.assertLess(hi, Fraction(-273751, 1000000))
        print(f"infinite nearest-neighbor Re K in [{float(lo):.10f}, {float(hi):.10f}]"
              " (endpoints rounded for display)")

    def test_exact_symbol_at_zero_total_momentum(self):
        # Direct replay of the PR 1070 fixture. No equal-omega shortcut.
        p = [(1, 0, 0, 0), (0, 1, 0, 0), (-1, -1, 0, 0)]
        spins = [0, 2, 2]
        v = sp.zeros(4, 1)
        for i, j, k in permutations(range(3)):
            r = tuple(-a for a in p[j])
            for mu in range(4):
                kd = C*symbol(r, p[k], mu)
                self.assertEqual((kd-(C*symbol(tuple(-a for a in p[k]),
                                                p[j], mu)).T).applyfunc(sp.simplify),
                                 sp.zeros(4))
                v -= G[mu][:, spins[i]]*kd[spins[j], spins[k]]
        expected = sp.Matrix([0, 1-sp.I/sp.sqrt(3), -2*sp.I+2*sp.I/sp.sqrt(3), 0])
        self.assertEqual((v-expected).applyfunc(sp.simplify), sp.zeros(4, 1))

    def test_direct_variation_including_seam(self):
        gen = OP["su_generators"](2)
        eps = 2.e-5
        for mu in range(4):
            def value(t):
                links = np.tile(np.eye(2, dtype=complex), (16, 4, 1, 1))
                # Two distinct positive links in a side-two direction.
                links[[0, 1 << (3-mu)], mu] = (np.cos(t/2)*np.eye(2)
                                                + 2*np.sin(t/2)*gen[0])
                block = OP["adjoint"](links, gen)
                d, _ = OP["overlap"](block, (2,)*4)
                return d.reshape(64, 3, 64, 3)[:, 1, :, 2]

            derivative = (value(eps)-value(-eps))/(2*eps)
            # The color element of ad(T_1) in row 2 and column 3 is -1.
            target = -ap_derivative(mu)
            self.assertGreater(np.linalg.norm(target), .1)
            np.testing.assert_allclose(derivative, target, atol=8.e-10, rtol=0)
            paired = np.kron(np.eye(16), OP["C"])@target
            np.testing.assert_allclose(paired, paired.T, atol=1.e-14, rtol=0)


if __name__ == "__main__":
    unittest.main()
