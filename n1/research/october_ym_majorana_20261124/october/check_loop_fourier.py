"""Exact bounds on fourfold October link-noise translations, at z = 183/50."""
from fractions import Fraction as F
from math import factorial


def bessel(d, z):
    """Enclose I_d(z) by its positive power series and a geometric tail."""
    half = z / 2
    term = half**d / factorial(d)
    total = term
    for j in range(1, 21):
        term *= half**2 / (j * (j + d))
        total += term
    ratio = half**2 / (21 * (21 + d))
    assert 0 < ratio < 1
    return total, total + term * ratio / (1 - ratio)


def arctan(x):
    total = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(16))
    return total, total + x**33 / 33


def verify():
    z = F(183, 50)
    i1lo, i1hi = bessel(1, z)
    mult = {}
    for d in range(2, 11):
        lo, hi = bessel(d, z)
        mult[d] = lo / i1hi, hi / i1lo

    # I_(d+1) / I_d <= (z/2)/(d+1) by comparing every positive series term.
    next_ratio = z / 22
    parseval_ratio = F(11, 10)**2 * next_ratio**8
    parseval_tail = 10**2 * mult[10][1]**8 / (1 - parseval_ratio)
    for name, dims, ceiling in (
        ("fundamental", range(2, 10), F(319, 1000)),
        ("adjoint", range(3, 10, 2), F(28, 1000)),
    ):
        upper = sum(d**2 * mult[d][1]**8 for d in dims) + parseval_tail
        lower = sum(d**2 * mult[d][0]**8 for d in dims)
        assert (ceiling - F(1, 1000))**2 < lower <= upper < ceiling**2
        print(f"{name} four-link Parseval TV bound < {ceiling}")

    # Exact leading, dimension-three TV contribution at orthogonal centers.
    a, b = arctan(F(1, 5))
    c, d = arctan(F(1, 239))
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c
    linear_ratio = F(11, 10) * next_ratio**4
    residual = sum(d * mult[d][1]**4 for d in (5, 7, 9))
    residual += 10 * mult[10][1]**4 / (1 - linear_ratio)
    lower = 6 * mult[3][0]**4 / pi_hi - residual
    upper = 6 * mult[3][1]**4 / pi_lo + residual
    assert F(1762, 100000) < lower <= upper < F(1766, 100000)
    print("adjoint four-link coefficient for unrestricted translations in (1762,1766)/100000")

    # For a radially nonincreasing fourfold kernel the extremizers remain the
    # antipode (fundamental) and orthogonal quaternion centers (adjoint).
    # The sign tests give the first two nonzero character integrals exactly.
    for name, first, second, first_integral, second_integral, bounds in (
        ("fundamental", 2, 4, F(8, 3), F(-16, 15), (269412, 269414)),
        ("adjoint", 3, 5, F(2), F(-2, 3), (17635, 17636)),
    ):
        lo = (first * first_integral * mult[first][0]**4 / pi_hi
              + second * second_integral * mult[second][1]**4 / pi_lo)
        hi = (first * first_integral * mult[first][1]**4 / pi_lo
              + second * second_integral * mult[second][0]**4 / pi_hi)
        remainder = sum(d * mult[d][1]**4 for d in range(second+2, 10, 2))
        remainder += 10 * mult[10][1]**4 / (1 - linear_ratio)
        assert bounds[0] < 10**6 * (lo - remainder)
        assert 10**6 * (hi + remainder) < bounds[1]
        print(f"{name} extremal four-link translations in {bounds}/1000000")


if __name__ == "__main__":
    verify()


def verify_variance():
    z = F(183, 50)
    den_lo, den_hi = bessel(1, z)
    mult = {d: (bessel(d, z)[0]/den_hi, bessel(d, z)[1]/den_lo) for d in range(2, 14)}
    for adj, ceiling in ((False, F(228,1000)), (True, F(527,1000000))):
        dims = range(3, 13, 2) if adj else range(2, 13)
        floor4 = F(1)
        range8 = F(0)
        for d in dims:
            worst = (-1)**((d-1)//2) if adj else d*(-1)**(d-1)
            aa = d*worst
            floor4 += aa * mult[d][0 if aa > 0 else 1]**4
            range8 += d*(d-worst)*mult[d][1]**8
        for power in (4, 8):
            ratio = F(14,13)**2*(z/28)**power
            tail = 13**2*mult[13][1]**power/(1-ratio)
            if power == 4:
                floor4 -= tail
            else:
                range8 += 2*tail
        assert floor4 > 0 and range8/(2*floor4) < ceiling
        print(f"adjoint={adj}, retained variance from the density minimum and its row diameter < {ceiling}")


if __name__ == "__main__":
    verify_variance()
