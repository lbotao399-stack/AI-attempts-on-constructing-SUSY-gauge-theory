"""Enclose the antipodal overlap and the adjoint Haar component of the October SU(2) link noise."""
from fractions import Fraction
from math import factorial


def pi_bounds():
    def atan_bounds(x):
        # Alternating series for arctan(x), x positive below one.
        partial = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(12))
        return partial, partial + x**25 / 25
    a, b = atan_bounds(Fraction(1, 5))
    c, d = atan_bounds(Fraction(1, 239))
    return 16*a - 4*d, 16*b - 4*c  # Machin's identity


def normalizer(z):
    term = Fraction(1)
    total = term
    for i in range(1, 19):
        term *= z*z/(4*i*(i+1))
        total += term
    ratio = z*z/(4*19*20)
    assert ratio < 1
    return total, total + term*ratio/(1-ratio)


def antipodal_numerator(z):
    pi_lo, pi_hi = pi_bounds()
    moments = [(Fraction(1), Fraction(1)), (4/(3*pi_hi), 4/(3*pi_lo))]
    lo = hi = Fraction(0)
    for n in range(30):
        if n >= 2:
            moments.append(tuple(value*Fraction(n-1, n+2) for value in moments[n-2]))
        t = (-z)**n / factorial(n)
        bounds = sorted(t * v for v in moments[n])
        lo += bounds[0]
        if n <= 28:
            hi += bounds[1]
    return lo, hi  # odd Taylor polynomial below exp(-zt), even above


def adjoint_numerator(z):
    # Projecting Haar S³ onto two coordinates gives uniform area on the disk.
    pi_lo, pi_hi = pi_bounds()
    lo_moment = hi_moment = Fraction(1)
    lo = hi = term = Fraction(1)
    for k in range(1, 15):
        lo_moment = ((2*k-1)*lo_moment - 4/(2**k*pi_lo))/(2*k)
        hi_moment = ((2*k-1)*hi_moment - 4/(2**k*pi_hi))/(2*k)
        assert 0 < lo_moment <= hi_moment <= 1
        term *= z*z/((2*k)*(2*k-1))
        lo += term*lo_moment/(k+1)
        hi += term*hi_moment/(k+1)
    ratio = z*z/(29*30)
    assert ratio < 1
    return lo, hi + term*ratio/(1-ratio)


def enclosures(z):
    lo, hi = normalizer(z)
    a, b = antipodal_numerator(z)
    c, d = adjoint_numerator(z)
    return ((a/hi, b/lo), (1/hi, 1/lo), (c/hi, d/lo))


def bessel_interval(n, z):
    term = (z/2)**n / factorial(n)
    total = term
    for k in range(1, 21):
        term *= z*z / (4*k*(k+n))
        total += term
    ratio = z*z / (4*21*(21+n))
    assert ratio < 1
    return total, total + term*ratio / (1-ratio)


def character_sum_bound(z, exponent, adjoint):
    # Dimension d corresponds to I_d(z)/I_1(z), also on the adjoint quotient for odd d.
    lower, _ = bessel_interval(1,z)
    total = sum(d*d*(bessel_interval(d,z)[1]/lower)**exponent for d in range(2,13)
                if not adjoint or d%2 == 1)
    d = 13
    first = d*d*(bessel_interval(d,z)[1]/lower)**exponent
    ratio = Fraction(d+1,d)**2 * (z/(2*(d+1)))**exponent
    assert ratio < 1
    return total + first/(1-ratio)  # include both parities in the tail


if __name__ == "__main__":
    for z, overlap, haar, adjoint in [(Fraction(91,25), 82, 258, 454), (Fraction(183,50), 81, 255, 451),
                                (Fraction(92,25), 79, 251, 448), (Fraction(37,10), 78, 248, 445)]:
        for (lo, hi), k in zip(enclosures(z), (overlap, haar, adjoint)):
            assert k < 1000*lo <= 1000*hi < k+1
        print(f"{z}: antipodal overlap in ({overlap},{overlap+1})/1000, "
              f"adjoint Haar component in ({haar},{haar+1})/1000, adjoint overlap in ({adjoint},{adjoint+1})/1000")

    z = Fraction(183, 50)
    for adjoint, maximum in [(False, Fraction(367,1000)), (True, Fraction(21,25000))]:
        deviation = character_sum_bound(z, 4, adjoint)
        energy = character_sum_bound(z, 8, adjoint)
        assert deviation < 1 and energy/(1-deviation) < maximum
        print(f"z={z}, adjoint={adjoint}: four-link retained variance fraction < {maximum}")
