"""Enclose the sharp one-clock Ward supremum throughout the period-36 mass interval."""
from fractions import Fraction as F
from math import ceil, floor

from sympy import Poly, symbols

from check_ward_earlier_planes import diagonal, fixed_readings
from check_ward_mass_bank import mass_bank
from check_ward_mass_planes import cap_bounds
from check_winding_origins import add, difference


def price(c):
    # The smallest excess over c is max (1-x)(x^5-c)/(2-x), x in [0,1].
    x = symbols('x')
    low, high = F(0), 1-c
    assert 0 < c < 1
    for _ in range(20):
        trial = (low+high)/2
        polynomial = Poly(trial*(2-x) - (1-x)*(x**5-c), x)
        assert polynomial.eval(0) > 0 and polynomial.eval(1) > 0
        if polynomial.count_roots(0, 1):
            low = trial
        else:
            high = trial
    return low, high


def verify():
    bank = mass_bank()
    width = F(1, 10**8)
    bounds = []
    for cell in range(-4, 4):
        fields = [{key: cap_bounds(table, gap, lambda row: row[key], (cell,))
                   for key in table[-4]} for table, gap in bank]
        plane, direct = fixed_readings(fields)
        e, w = diagonal(plane, -1, 1)
        tau1, tau2 = direct[1]
        # Rectangular uncertainty on the two mixing readings and two norms.
        a0, a1 = difference(tau1, tau2)
        t0, t1 = add(tau1, tau2)
        a0, a1 = a0-2*width, a1+2*width
        b0, b1 = -t1-2*width, -t0+2*width
        e0, e1, w0, w1 = e[0]-width, e[1]+width, w[0]-width, w[1]+width
        assert min(a0,b0,e0,w0) > 0
        cl, ch = a0/b1, a1/b0
        dl, dh = b0**2/(e1*w1), b1**2/(e0*w0)
        assert F(1,32) < cl <= ch < 1 and F(1,4) < dl <= dh < 1
        # Every maximising node satisfies x^5>c, hence x>1/2.
        low = price(ch)[0]
        high = price(cl)[1]
        # 2 sup(P/Z^2) = b [ excess*(W-b^2/E) - a*b/E ].
        lower = low*(w0-b1**2/e0) - a1*b1/e0
        upper = high*(w1-b0**2/e1) - a0*b0/e1
        assert lower <= upper < 0
        bounds.append((floor(10**18*b1*lower/2), ceil(10**18*b0*upper/2)))
        # At t-1 put fixed diagonal masses on nodes 8 and 16. The node 1
        # carries the remaining diagonals. Two tail cross terms fit both slopes.
        tail = F(1, 10**7)
        assert min(e0,w0) > 2*tail
        for node, other in ((8,16),(16,8)):
            assert (other**12*b1+a1)/(abs(other**12-node**12)*(node**2-1)) < tail
    print('10^18 sharp four-reading supremum by mass cell', bounds)
    overall = min(v[0] for v in bounds), max(v[1] for v in bounds)
    assert overall == (-1232974, -967495)
    print('whole cap', *overall)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
