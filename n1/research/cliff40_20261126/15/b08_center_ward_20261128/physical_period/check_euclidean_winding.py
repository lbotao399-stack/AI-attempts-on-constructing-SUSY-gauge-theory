"""Exact Clifford bond identity, parity projections and torus image distances."""
from fractions import Fraction
from itertools import product

import sympy as sp
from sympy.physics.matrices import msigma


def check_bonds():
    gamma = [sp.kronecker_product(msigma(3), sp.eye(2))]
    gamma.extend(sp.kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3))
    p = sp.Matrix([1 + sp.I, -2, 3*sp.I, 1])
    q = sp.Matrix([3, 2 - sp.I, -1 + sp.I, -2*sp.I])
    total = sp.zeros(4)
    square = 0
    for i, blade in enumerate(gamma):
        scale = sp.Rational(i+3, i+2)
        c, s = (scale+1/scale)/2, (scale-1/scale)/2
        B = (c-1)*sp.eye(4)+s*blade
        delta = q-p
        lhs = -2*sp.re((p.H*B*q)[0])
        rhs = (delta.H*B*delta - p.H*B*p - q.H*B*q)[0]
        assert sp.simplify(lhs-rhs) == 0
        assert sorted(B.eigenvals()) == sorted((scale-1, 1/scale-1))
        total += s*blade
        square += s*s
    assert total**2 == square*sp.eye(4)


def walsh(values):
    return [sum(Fraction((-1)**((a & s).bit_count()), 16)*value
                for s, value in enumerate(values)) for a in range(16)]


def check_mode_recovery():
    vacuum = [4+i*i+(-1)**i for i in range(16)]
    vacuum[3] = 0
    marked = [(5*i+1)**2-4 for i in range(16)]
    f, p = walsh(vacuum), walsh(marked)
    f2 = walsh([x*x for x in vacuum])
    border = walsh([x*y for x, y in zip(vacuum, marked)])
    for a in range(16):
        if a:
            assert 2*f[0]*f[a] == f2[a]-sum(f[b]*f[a ^ b] for b in range(1, 16) if b != a)
        assert f[0]**2*p[a] == (f[0]*border[a]
            - sum(f[b]*border[a ^ b] for b in range(1, 16))
            + sum(f[b]*f[c]*p[a ^ b ^ c] for b in range(1, 16) for c in range(1, 16)))


def check_images():
    n = 3
    cases = 0
    for delta in product(range(n), repeat=4):
        squared = []
        for a in range(16):
            dist = [min(abs(d+n*k) for k in range(-2, 3) if k % 2 == (a >> i) & 1)
                    for i, d in enumerate(delta)]
            squared.append(sum(d*d for d in dist))
        assert max(squared) <= 4*n*n
        for a, target in enumerate(squared):
            for b in range(16):
                left, right = n*n*b.bit_count(), squared[a ^ b]
                # sqrt(target) <= sqrt(left) + sqrt(right), without rounding.
                excess = target-left-right
                assert excess <= 0 or excess*excess <= 4*left*right
                cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check_bonds()
    check_mode_recovery()
    print(f"Four Clifford bonds, sixteen singular-seam projections and {check_images()} image triangles passed.")
