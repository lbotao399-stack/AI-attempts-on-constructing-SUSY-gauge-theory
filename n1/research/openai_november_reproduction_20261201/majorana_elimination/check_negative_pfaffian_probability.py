"""Rational endpoint determinants, complement gap, and physical sign-ball prices."""
from fractions import Fraction
from itertools import product
from math import isqrt


def upper_sqrt(value):
    scale = 1 << 160
    return Fraction(isqrt(value.numerator*scale**2 // value.denominator) + 1, scale)


def ceiling_log2(value):
    assert value >= 1
    power = value.numerator.bit_length() - value.denominator.bit_length()
    return power + int(value > (1 << power))


def price(side, mass_size):
    volume = side**4
    r = mass_size**2/(2**30*side**8)
    g = r**3/(1024*side)
    radius = g/32
    base_gap = min(Fraction(1, side**4), mass_size/(1024*side**2))
    assert 4*upper_sqrt(r) < base_gap/2
    assert g < base_gap/2 and 8*radius < g/2
    sine_squared = 2*r-r*r
    for center in (True, False):
        u = 1-4*r/side if center else Fraction(1)
        b = u+r
        q_squared = sine_squared*(b*b+sine_squared-1)**2/b**4
        y = (b+sine_squared/b)**2 - sine_squared/b**2
        z = u**(side-2)
        assert 4*r**3 <= q_squared <= 36*r**3
        assert Fraction(1, 2) < y*z < 2
        determinant = (q_squared-(y*z-1)**2)/(y*z)
        if center:
            assert abs(y*z-1) <= 40*r**2 and determinant >= r**3
        else:
            assert y-1 >= 4*r and determinant <= -r**2
        # Sum-of-rows bound for exceptional transfers; both signs of sin(eta).
        off = upper_sqrt(sine_squared)/b
        step = max(1/b+off, b+sine_squared/b+off)
        assert step <= 1+4*upper_sqrt(r)
        assert step**2/u**side <= 2

    # Use e^(-beta V * energy) >= N^(-4V) at beta=4 log N.
    assert mass_size**2/2+2*mass_size+96*upper_sqrt(r)+24*radius < 1
    cost_per_site = (6*ceiling_log2(18/g) + 4*ceiling_log2(16/radius**3)
                     + 4*ceiling_log2(Fraction(side)))
    return cost_per_site*volume


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable the exact certificate assertions.")
    for n, d in product((36, 39, 45, 48), (Fraction(1, 2592), Fraction(1, 5))):
        print(n, d, "each sign has probability greater than 2 to the power", -price(n, d))
    for n in (36, 39, 45, 48):
        price(n, Fraction(1, n**3))
    print("12 exact opposite-sign determinant and physical neighborhood prices passed.")
