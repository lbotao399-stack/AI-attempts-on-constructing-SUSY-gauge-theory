"""Exact free-slice moments and bounds for the two-history lower-side determinant."""
from fractions import Fraction as Q
from itertools import product
from math import ceil


def momentum_moment(power):
    # A constant Fourier monomial is a returning spatial walk. Each shift in
    # H has coefficient 1/2; lengths 2 and 4 do not wind at period 36.
    returning = 0
    for path in product((-3,-2,-1,1,2,3), repeat=power):
        counts = [0]*3
        for step in path:
            counts[abs(step)-1] += 1 if step>0 else -1
        returning += counts == [0]*3
    return Q(returning, 2**power)


def main():
    n = 36
    volume = n**4
    component = 16*(6*2)**2*n**3
    assert component == 2304*n**3
    assert (16*12000)**2*2 < (6*n**3)**2
    second, fourth = momentum_moment(2), momentum_moment(4)
    assert (second,fourth) == (Q(3,2),Q(45,8))
    free = Q(1,4)+second/64+fourth/1024*Q(16,7)
    assert free == Q(1025,3584)
    assert ceil(7776*free) == 2224
    assert Q(2593,2591)**1296 < Q(11,4)
    assert 6*volume == 1296*7776
    narrow = 4*component**2*2592**2*Q(11,4)**4448
    narrow *= Q(9*volume,12000*5184)**5184
    assert narrow < Q(1,2**2500)
    # With k=V, bound the square of the exponential's per-site base.
    assert 12*free < Q(7,2)
    assert 3**7*Q(9,12000)**2 < Q(1,256)
    assert 4*component**2*4 < 2**58 and 4*volume-58 > 6_000_000
    assert 3*2592*Q(11,4)**2224 / 9**1296 < Q(1,2**849)
    for delta in (Q(1,2592), Q(1,2), Q(3,4)):
        r = 4/(4+delta)
        assert (4+delta)**2*(1-r)**2 == delta**2
        assert (4+delta)**2*(1+r)**2 == (8+delta)**2
    print('Closed-walk moments, spin seams, both signed determinant bounds and sheet bound passed.')


if __name__ == '__main__':
    main()
