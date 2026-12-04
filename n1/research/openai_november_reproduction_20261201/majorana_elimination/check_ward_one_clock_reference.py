"""Bound the first reverse-spin electric slope in the ordered thermal comparison."""
from itertools import combinations_with_replacement
from math import factorial, prod

from check_finite_thermal_negative_ward import iv, rational_enclosure


def coefficient(zero_mode, cutoff=22):
    # Uniform spatial shell estimates, including all three component signs.
    numerator = iv.mpf(0)
    denominator = iv.mpf(zero_mode)
    for modes in combinations_with_replacement(range(cutoff+1), 3):
        if modes == (0,0,0):
            continue
        count = factorial(3) // prod(factorial(modes.count(j)) for j in set(modes))
        count *= 2**sum(j != 0 for j in modes)
        z = 2*iv.pi*iv.sqrt(sum(j*j for j in modes))
        short, long = iv.exp(-z/3), iv.exp(-2*z/3)
        weight = count/(1-iv.exp(-z))
        numerator += weight*z**2*(short-long)
        denominator += weight*z*(short+long)
    # At maximum spatial index l>=1, count=24l²+2, 6l<z<11l.
    # The inverse Bose denominator is <2; the decay is at least exp(-2l).
    l = cutoff+1
    assert (iv.mpf(l+1)/l)**4 * iv.exp(-2) < iv.mpf(1)/2
    n_tail = 2*26*2*121*l**4 * iv.exp(-2*l)
    d_tail = 2*26*4*11*l**3 * iv.exp(-2*l)
    return -(numerator+iv.mpf([0,n_tail.b]))/(2*(denominator+iv.mpf([0,d_tail.b])))


if __name__ == '__main__':
    iv.dps = 42
    for sector, expected in ((3,(-5211734877,-5211734876)), (2,(-5409164593,-5409164592))):
        bounds = rational_enclosure(coefficient(sector), 10**9)
        assert bounds == expected
        print('zero-sector electric coefficient', sector,
              '10^9 N (centered reverse electric slope)/p+ limit', bounds)
    assert 4*2591**4096 < 2592**4096 < 8*2591**4096
