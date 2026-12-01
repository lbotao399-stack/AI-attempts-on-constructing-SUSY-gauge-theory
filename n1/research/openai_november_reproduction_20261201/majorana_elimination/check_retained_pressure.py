"""Exact two-site mass saturation, Schur minors and pressure constants."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial


def charge():
    result = [[0] * 12 for _ in range(12)]
    for j in range(6):
        value = (-1) ** j
        result[2*j][2*j+1] = value
        result[2*j+1][2*j] = -value
    return result


def pfaffians(matrix):
    @lru_cache(maxsize=None)
    def minor(slots):
        if not slots:
            return 1
        first = slots[0]
        return sum((-1)**(j+1) * matrix[first][k] * minor(slots[1:j] + slots[j+1:])
                   for j, k in enumerate(slots[1:], 1) if matrix[first][k])
    return minor


def check_site_saturation(singular):
    c = charge()
    indices = tuple(range(12))
    pf_c = pfaffians(c)(indices)
    killed = [[-c[i][j] * (2 + i//2) for j in indices] for i in indices]
    retained = [[c[i][j] * (0 if singular and i >= 10 else 1+i//2)
                 for j in indices] for i in indices]
    shear = [[(i == j) - 2*(j == (i+1) % 12) for j in indices] for i in indices]
    mixed = [[sum(killed[i][k]*shear[k][j] for k in indices) for j in indices]
             for i in indices]
    corner = [[retained[i][j] + sum(shear[k][i]*mixed[k][j] for k in indices)
               for j in indices] for i in indices]
    # Shift the twelve retained coordinates by the original additive mass.
    def full(shift):
        return ([killed[i] + mixed[i] for i in indices] +
                [[-mixed[j][i] for j in indices] +
                 [corner[i][j]-shift*c[i][j] for j in indices] for i in indices])

    amplitude = pfaffians(full(0))
    reduced = pfaffians(retained)
    pf_e = pfaffians(killed)(indices)
    counts = 0
    for degree in range(0, 13, 2):
        for missing in combinations(indices, degree):
            slots = indices + tuple(12+i for i in missing)
            assert amplitude(slots) == pf_e * reduced(missing)
            counts += 1
    assert (amplitude(tuple(range(24))) == 0) == singular
    # Sixth forward difference divided by 6! is the leading coefficient.
    leading = Fraction(sum((-1)**(6-s)*comb(6,s)*pfaffians(full(s))(tuple(range(24)))
                           for s in range(7)), factorial(6)*pf_c**2)
    assert leading == Fraction(pf_e, pf_c) > 0
    print(f"singular={singular}, oriented saturated coefficient={leading}, {counts} minors")


def check_constants():
    mass = -Fraction(1, 40)
    spatial = sum(Fraction(comb(6,j), 64)/(1+mass+j) for j in range(7))
    assert spatial == Fraction(24576081257960, 85950509453991)
    assert spatial**10*(8*(12+mass))**2*Fraction(5,4)**15 < Fraction(24,25)
    assert 12+Fraction(1,2592) < Fraction(229,100)**3
    assert (1+Fraction(229,100)**2)**3 < Fraction(63,4)**2
    print("spatial trace and rational mass and saturation endpoints passed")


if __name__ == "__main__":
    for zero in (False, True):
        check_site_saturation(zero)
    check_constants()
