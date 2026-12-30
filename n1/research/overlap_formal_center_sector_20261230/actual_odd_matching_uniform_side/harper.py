"""Rational checks of the uniform supersolution constants.

Run python3 -I -B harper.py. All estimates cover 0 < theta <= 16/1000.
There is no lattice sampling or floating point arithmetic.
"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def main():
    # The remainder constants for exp through degrees 2 and 3 follow
    # from a tail majorized by ratios <= 1/(n+1) for |t| <= 1.
    h = F(16, 1000)
    tail3, tail4 = (F(n+1, n*factorial(n)) for n in (3, 4))
    assert tail3 == F(2, 9) and tail4 == F(5, 96)
    a0, a1, b0 = F(4999, 10000), F(501, 1000), F(999, 1000)
    # cos, sin bounds in Real.cos_bound and Real.sin_bound
    assert F(1, 2) - tail4*h**2 >= a0
    assert F(1, 2) + tail4*h**2 <= a1
    assert 1-h**2/6-h**4/100 >= b0 and h**2/100 < F(1, 6)
    # exp argument z = -a cos x, |z| <= a1 * theta
    e0, err = F(99, 100), F(13, 100)
    assert 1-a1*h >= e0 and a1**2 * (F(1, 2) + tail3*a1*h) <= err
    # cosh(t) <= 1 + V - c*V^2 and (sinh(t)-t)t >= 0
    c = F(29, 100)
    assert F(1, 2)-4*tail4 >= c and F(1, 6) > tail4
    # ground comparison retains a positive quadratic correction
    ground, quad = F(493, 1000), F(27, 100)
    assert a0 - 3*err*h >= ground and e0*c-a1*h >= quad
    assert ground > F(49, 100)
    # puncture gain, followed by completing one square
    gain = F(49, 100)
    assert e0 * b0**2 / 2 >= gain
    puncture = ground + 2*gain - gain**2*h/(4*quad)
    assert puncture > F(146, 100)
    print(f"Ground comparison >= {ground} theta + {quad} V^2")
    print(f"Puncture comparison >= {puncture} theta > 1.46 theta")


if __name__ == "__main__":
    main()
