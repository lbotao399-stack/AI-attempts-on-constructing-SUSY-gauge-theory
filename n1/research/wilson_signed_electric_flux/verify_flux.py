"""Finite checks for the temporal Wilson kernel, cube packing and Bessel bounds."""

from collections import Counter
from itertools import product
from math import comb, factorial

import mpmath as mp
import sympy as sp


def cube_checks():
    # A tuple gives the base vertex and the two oriented plane axes.
    for n in range(3, 10):
        t, i, j = 0, 1, 2
        selected = set(range(0, 2*(n//2), 2))
        assert 3*len(selected) >= n
        marked = set()
        usage = Counter()
        for x in product(range(n), repeat=3):  # fourth coordinate is unchanged
            if x[j] not in selected:
                continue
            marked.add((x, (t, i)))
            for axis, plane in ((j, (t, i)), (i, (t, j)), (t, (i, j))):
                neighbor = list(x)
                neighbor[axis] = (neighbor[axis]+1) % n
                usage[tuple(neighbor), plane] += 1
                if axis != j:
                    usage[x, plane] += 1
        assert not marked.intersection(usage)
        assert sum(usage.values()) == 5*len(marked) and max(usage.values()) == 2
    print('Exact cube face removal: five unmarked faces, maximal reuse two, periods 3..9')


def reference_coefficients():
    # e^(-x) I_s(x) is the law of an integer symmetric Poisson difference.
    # At order k in e^x times the character identity, finite walk coefficients suffice.
    for k in range(18):
        multiplicities = Counter({2*j-k: comb(k, j) for j in range(k+1)})
        for power, expected in ((0, 2**k), (2, k*2**k), (4, (3*k*k-2*k)*2**k)):
            assert sum(weight*label**power for label, weight in multiplicities.items()) == expected
    x = sp.symbols('x')
    for nu in range(1, 9):
        # Divide the two Bessel series after removing their leading powers of x.
        def series(order):
            return sum(x**(2*k)/(2**(2*k+order)*factorial(k)*factorial(order+k)) for k in range(4))
        r = (x*series(nu+1)/series(nu)).series(x, 0, 4).removeO()
        lower = ((sp.sqrt(x*x+(nu+1)**2)-nu-1)/x).series(x, 0, 4).removeO()
        assert sp.expand(r-lower) == x**3/(8*(nu+1)**3*(nu+2))
    print('Exact reference-law even moments and Riccati lower barrier coefficients')


def fourier_checks():
    with mp.workdps(50):
        for beta in (4, 13, 64, 256):
            x = mp.mpf(beta)
            labels = range(1, 2*beta+101)  # dimension l+1
            weights = [2*d*d*mp.exp(-x)*mp.besseli(d, x)/x for d in labels]
            assert abs(sum(weights)-1) < mp.mpf('1e-29')
            assert abs(sum(d*d*p for d, p in zip(labels, weights))-(1+3*x)) < mp.mpf('1e-26')
            for t in (mp.mpf('0.4'), mp.mpf('2.1')):
                angle = t/mp.sqrt(x)
                actual = sum(p*mp.sinc(d*angle) for d, p in zip(labels, weights))
                expected = mp.sinc(angle)*mp.exp(-2*x*mp.sin(angle/2)**2)
                assert abs(actual-expected) < mp.mpf('1e-29')
            for d in (1, 2, 5, 16, 64, 237):
                val = d-1 + x*(mp.besseli(d+1, x)/mp.besseli(d, x)-1)
                assert mp.sqrt(x*x+(d+1)**2)-x-2 < val
                assert val < mp.sqrt(x*x+(d+mp.mpf('0.5'))**2)-x-mp.mpf('1.5')
                doubling = -x-mp.log(2)+mp.log(mp.besseli(d, 2*x)/mp.besseli(d, x))
                assert doubling >= mp.log(2)*((mp.sqrt(x*x+(d+1)**2)-x)/2-2)
    print('Numerical SU(2) character transform, reference second moment and signed multiplier barriers')


if __name__ == '__main__':
    cube_checks()
    reference_coefficients()
    fourier_checks()
