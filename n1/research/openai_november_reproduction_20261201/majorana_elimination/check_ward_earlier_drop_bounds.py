"""Rational bounds for the physical Ward quotient from two earlier clover clocks."""
from fractions import Fraction as F


def check():
    # Forward norms use the early dominant weight as unit.
    s = F(1, 8192)
    r = F(9, 50)
    v = F(1, 65536)
    low, high = F(1, 24), F(3, 64)
    level = F(1, 16) + 4*s
    assert F(1, 32) < r*r
    assert F(1, 4)-s*s > F(2, 9)
    assert F(13, 36)*F(2, 9)-F(11, 162) == F(1, 81)
    assert F(1, 16)-4*s-s*s/4-2*r*level > F(1, 26)
    assert level*(1+2*r)+F(1, 32)+4*s*s+4*s*r+16*v*(1+r)**2 < F(1, 8)
    assert low*(1-r)-2*s*(1+r)-4*s*s*high-4*v*(1+r) > F(1, 30)
    assert -r*(high+2*s)-4*v*(1+r) > -F(1, 112)
    slope_upper = (high+2*s)*(1+r)+4*v*(1+r)
    other_upper = r*(high+2*s)+F(1, 256)+4*v*(1+r)
    assert slope_upper+other_upper < F(2, 25)
    assert F(1, 26*30)-F(1, 8*112) == F(29, 174720)
    assert F(2, 25*8) == F(1, 100)
    assert (1-4*s*s-2*r)*low-2*s*(1+2*r)-(1+r)**2/32768 > F(1, 39)
    assert (1-4*s*s)*low-2*s-F(3, 32*32)-F(1, 32768) > F(1, 27)
    assert F(100, 39*27) == F(100, 1053)

    # h/(4h-1) decreases. Use the first admissible h and e > 8/3.
    h = 1024
    assert F(h, 4*h-1)*F(10, 27) < F(3, 32)
    price = F(h, 4*h-1)*F(3, 8)
    assert price/32 < F(1, 324) and price < F(1, 8)
    assert F(1, 324)-F(33, 4)*v > F(1, 648)
    assert F(1, 108)-4*v > F(1, 128)
    assert F(2, 648*128) == F(1, 41472)
    # Square the positive endpoints of the rounding inequality.
    assert F(2592, 2591) < (1+2*s)**2
    fixed = F(2591, 2592)
    assert F(1, 2)-s < fixed**1796 < F(1, 2)+s
    assert 4*fixed**(2*1796-1) > 1 > 4*fixed**(2*1796+1)
    print("target-clock level, slope, both determinants, mass quotient and rounding passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
