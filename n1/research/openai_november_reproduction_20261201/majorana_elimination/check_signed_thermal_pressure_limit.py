"""Arithmetic controls for thermal concatenation, tilings and signed pressure slopes."""
from fractions import Fraction as F
from itertools import product


def normalized_trace(levels, length):
    return sum((x/max(levels))**length for x in levels)


def test_concatenations():
    for spectrum in ((F(0),F(1,3),F(2)), (F(3),F(3),F(2),F(2,17))):
        overhead = normalized_trace(spectrum, 2)
        for left, right in product(range(2,15),repeat=2):
            join = (normalized_trace(spectrum, left+right)/
                    (normalized_trace(spectrum,left)*normalized_trace(spectrum,right)))
            assert 1/overhead**2 <= join <= 1


def test_costs():
    for pieces in range(1,16):
        count = sum((pieces-1)*pieces**(3-d) for d in range(4))
        assert count == pieces**4-1
    for a in (4**3, 5*7*9, 12*8*16):
        trace_power = -F(18*a-9,2)
        lambda_power = -F(9*a,2)-F(9,2)
        assert trace_power-2*lambda_power == F(27,2)


def test_kink_secants():
    # One-sided subgradients at an actual kink, with a uniformly displaced kink.
    displacement, h = F(1,200), F(1,20)
    for j in range(-80,81):
        x = F(j,1000)
        limit = lambda y: 5*max(y,0)
        finite = lambda y: 5*max(y-displacement,0)
        eps = 5*displacement
        assert abs(finite(x)-limit(x)) <= eps
        slopes = [0] if x < displacement else [5] if x > displacement else [0,5]
        for slope in slopes:
            assert (limit(x)-limit(x-h)-2*eps)/h <= slope
            assert slope <= (limit(x+h)-limit(x)+2*eps)/h
    assert 5*displacement < 24*h+2*eps/h


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    test_concatenations()
    test_costs()
    test_kink_secants()
    d = F(1,2592)
    assert 6*(1/(5+2*d+d*d*10/8)-d*10/(16*(1-d))) > F(119,100)
    for w in product((F(0),F(1,4),F(1),F(2)),repeat=4):
        for m in (-2*d,F(0),2*d):
            kinetic = sum(w)
            original = (kinetic+m)**2+sum(u*(2-u) for u in w)
            split = m*m+2*(1+m)*kinetic+2*sum(w[i]*w[j] for i in range(4) for j in range(i))
            assert original == split
            if kinetic:
                assert original/kinetic <= m*m/kinetic+2*(1+m)+3*kinetic/4
    print('338 signed-transfer spectral joins, rectangular tree exponents and mass secants; 768 flat symbols and the rational slope floor passed.')
