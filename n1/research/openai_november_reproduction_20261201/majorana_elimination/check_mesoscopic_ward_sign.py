"""Neumann-box geometry, Haar chord simplex, and signed row normalization."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

import sympy as sp


def check_neumann():
    for length in (3,4,5,6):
        laplace = sp.zeros(length)
        for i in range(length-1):
            laplace[i,i] += 1
            laplace[i+1,i+1] += 1
            laplace[i,i+1] -= 1
            laplace[i+1,i] -= 1
        laplace /= 2
        lam = sp.Symbol("lam")
        char = laplace.charpoly(lam).as_expr()
        assert sp.simplify(char.subs(lam,1-sp.cos(sp.pi/length))) == 0
        assert laplace.rank() == length-1
    boxes = 0
    for ell in (8,12,16,31):
        for sides in product((ell,ell+1,2*ell), repeat=4):
            sites = prod(sides)
            edges = sum(sites - sites//side for side in sides)
            assert edges >= (4-F(4,ell))*sites
            assert edges - 8*(sites//16) >= 3*sites
            d = F(1,256*ell**2)
            assert 16*ell**2*d <= F(1,16)
            assert 2*8*sites*d + 8*edges*d <= 48*sites*d
            boxes += 1
    return boxes


def check_haar():
    u = sp.Symbol("u", real=True)
    # If the squared chord is q=2(1−u), Haar on the sphere has density 1/2 in u.
    q = sp.Symbol("q", positive=True)
    assert sp.integrate(sp.Rational(1,2), (u,1-q/2,1)) == q/4
    for bonds in range(1, 10):
        for total in (F(1,4),F(4),F(9,2),F(10)):
            # Inclusion-exclusion for the exact simplex intersected with [0,4]^bonds.
            divisor = factorial(bonds)*4**bonds
            probability = sum((-1)**i*comb(bonds,i)*max(F(0),total-4*i)**bonds
                              for i in range(bonds+1))/divisor
            assert 0 <= probability <= min(F(1), total**bonds/divisor)
    identity = sp.eye(3)
    rotation = sp.Matrix([[sp.Rational(3,5),-sp.Rational(4,5),0],
                          [sp.Rational(4,5),sp.Rational(3,5),0], [0,0,1]])
    assert rotation.T*rotation == identity and rotation.det() == 1
    spin = sp.diag(1,1,0,0)
    direct = sp.kronecker_product(spin, rotation-identity)
    reverse = sp.kronecker_product(sp.eye(4)-spin, rotation.T-identity)
    assert sp.diag(direct,reverse).rank() == 8


def check_signed_rows():
    weights = (F(1,3),F(1,6),F(1,2))
    p = (F(2),-F(1,8),F(3,2))
    clip = (F(2),F(1,2),F(2))
    def integral(row):
        return sum(w*x for w,x in zip(weights,row))
    z, za, zc = integral(p), integral(map(abs,p)), integral(clip)
    bad = sum(w*h for w,h,s in zip(weights,clip,p) if s < 0)/zc
    assert 0 < za-z <= 2*zc*bad and 1 <= zc/z <= 2
    for row in product((-1,0,1), repeat=3):
        raw = [s*h for s,h in zip(row,clip)]
        signed = integral(raw)/z
        positive = integral([x if s>0 else -x for x,s in zip(raw,p)])/za
        assert abs(signed-positive) <= 2*(zc/z)*bad*(1+zc/za)
    assert 1-2*F(65,128) == -F(1,64)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    boxes = check_neumann()
    check_haar()
    check_signed_rows()
    print(f"{boxes} Neumann boxes, 36 Haar simplex checks, the rank-eight link,"
          " 27 signed-to-absolute comparisons and the logarithmic threshold passed.")
