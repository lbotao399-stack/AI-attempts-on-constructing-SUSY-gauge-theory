#!/usr/bin/env python3
"""Exact finite checks of the occupied and auxiliary readings and the plane term."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_reflection import gamma, G, I, one


def columns():
    # Each coordinate records whether both slots of a pair are occupied.
    # Use rational eigenvalues of the one-pair evolution, with product one.
    r = sp.Rational
    count = 0
    for weights in [(2, r(1, 2)), (3, r(2, 3), 2, r(1, 4)),
                    (r(1, 2), 3, 5, r(1, 3), 2, r(1, 5))]:
        assert prod(weights) == 1
        weights = tuple(map(sp.Rational, weights))
        n = len(weights)
        labels = list(product([0, 1], repeat=n))
        y = sp.Matrix([prod(w**b for w, b in zip(weights, s)) for s in labels])
        target = labels.index(tuple(int(bool(w > 1)) for w in weights))
        occupied = sp.eye(2**n)[:, target]
        empty = sp.eye(2**n)[:, 0]
        assert y[0] == 1 and occupied[0] == 0
        v = y/y[target]
        p = prod(1+min(w, 1/w)**2 for w in weights)
        assert v.dot(v) == p and occupied.dot(v) == 1
        for ref in [occupied, (3*occupied+4*sp.eye(2**n)[:, 1])/5]:
            assert ref.dot(ref) == 1 and ref.dot(occupied) != 0
            read = ref*empty.H
            assert ref.dot(read*y) == 1 and ref.dot(read*occupied) == 0
            for s in (0, 1, 1/p, (3+4*I)/5, -I):
                diff = occupied-s*v
                error = sp.expand((diff.H*diff)[0])
                rhs = 1-1/p+p*(sp.conjugate(s)-1/p)*(s-1/p)
                assert sp.expand(error-rhs) == 0 and error > 0
                # The rank-one operator divided by the norm of diff attains equality.
                a = ref*diff.H
                assert sp.expand((ref.H*a*diff)[0]-error) == 0
                assert sp.expand((a*a.H).trace()-error) == 0
                count += 1
    print(f"{count} scalar and rank-one tests, including complex scalars")


def zero(m):
    return all(sp.expand(x) == 0 for x in m)


def sample(n, seam, cosines, sines, w, direct):
    """Invert the antiperiodic time chain without Fourier expansion."""
    assert all(c*c+s*s == 1 for c, s in zip(cosines, sines))
    d = 3-sum(cosines)
    t = sum(s*s for s in sines)+w*w
    z = 1+d*d+t
    assert z > 2*d > 0
    shift = sp.zeros(n)
    for i in range(n-1):
        shift[i, i+1] = 1
    shift[n-1, 0] = seam
    c = (shift+shift.T)/2
    den = (z*sp.eye(n)-2*d*c).inv()
    b, l, c2 = den[0, 0], (c*den)[0, 0], (c*c*den)[0, 0]
    a, s = d*l-c2, b-c2
    assert z*b-2*d*l == 1 and z*l == 2*d*c2
    # Chebyshev recurrence for r^n+r^(-n), r+r^(-1)=z/d.
    f, h = 2, sp.Rational(z)/d
    for _ in range(1, n):
        f, h = h, z*h/d-f
    rem = s*s-a*a-l*l*t
    assert (4*d*d)*rem == 1-(z*z-4*d*d)*b*b == -4*seam/(h-2*seam)
    assert rem*seam < 0
    spin = w*G+sum((x*g for x, g in zip(sines, gamma)), sp.zeros(4))
    gp = a*one-I*l*spin+s*gamma[3]
    gm = a*one-I*l*spin-s*gamma[3]
    if direct:
        # Independently assemble the actual 4N-dimensional spin matrix.
        # Verify the two columns of blocks entering the mixed derivative.
        k = sp.kronecker_product
        D = k(d*sp.eye(n)-c, one)+k(sp.eye(n), I*spin)+k((shift-shift.T)/2, gamma[3])
        rhs = sp.eye(4*n)[:, :8]
        # Use the scalar inverse as a candidate, then multiply by the full
        # Wilson matrix. The identity certifies the solution uniquely.
        inverse_columns = (k(den, one)*D.H[:, :8]).applyfunc(sp.expand)
        assert zero(D*inverse_columns-rhs)
        # Solve independently by treating a complex vector as two real vectors.
        x, y = D.as_real_imag()
        both = x.row_join(-y).col_join(y.row_join(x))
        real = both.inv(method="DM")[:, :8]
        assert zero(real[:4*n, :]+I*real[4*n:, :]-inverse_columns)
        assert zero(inverse_columns[:4, 4:8]-gm)
        assert zero(inverse_columns[4:8, :4]-gp)
    v = sines[1]*one+I*cosines[1]*gamma[1]
    assert zero(v.H*v-one)
    val = -sp.expand((gm*v*gp*v).trace()).as_real_imag()[0]/4
    rhs = rem+2*(a*cosines[1]-l*sines[1]**2)**2+2*l*l*(t-sines[1]**2)
    assert val == rhs
    if seam == -1:
        assert 4*val >= 8*l*l*w*w
        if d >= 3 and 1 <= abs(w) <= 2:
            assert l > Q(1, 1024) and 4*val > Q(1, 2**17)


def planes():
    p = sp.Rational
    modes = [
        # All three axes at pi/2 occur on the N=6 antiperiodic grid.
        ((0, 0, 0), (1, 1, 1)),
        ((p(3, 5), -p(5, 13), p(8, 17)), (p(4, 5), p(12, 13), -p(15, 17))),
        ((0, -1, -p(7, 25)), (-1, 0, p(24, 25))),
        ((p(3, 5), p(24, 25), p(12, 13)), (p(4, 5), p(7, 25), p(5, 13))),
    ]
    count = 0
    full = 0
    for n, seam, (c, s), w in product((4, 6, 8, 12), (-1, 1), modes, (0, 1, -2, p(4, 3))):
        direct = (n == 4 and c == modes[1][0] and w == 1) or (n == 6 and c == (0, 0, 0))
        sample(n, seam, c, s, w, direct)
        full += int(direct)
        count += 1
    assert Q(6, 112*44) > Q(1, 1024)
    assert 8*Q(1, 1024)**2*Q(1, 4)*Q(1, 2) == Q(1, 2**20)
    assert 32*Q(1, 2**26) == Q(1, 2**21)
    assert 4*(Q(1, 2**20)-Q(1, 2**21)) == Q(1, 2**19)
    print(f"{count} spin traces and seams, {full} full time-chain inverses, surface constants")


if __name__ == "__main__":
    columns()
    planes()
