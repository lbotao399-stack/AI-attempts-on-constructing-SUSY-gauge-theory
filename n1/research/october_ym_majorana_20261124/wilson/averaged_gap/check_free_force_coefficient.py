"""Rigorous Brillouin boxes for the two physical Wilson force coefficients."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt


SCALE = (1 << 40)*2592


def ceildiv(n, d):
    return -(-n//d)


def ceilroot(square):
    root = isqrt(square)
    return root + (root*root < square)


def trigonometric_cells(side):
    # Outward-rounded cosine enclosures at k*pi/side by exact half angles.
    cosine = [(SCALE, SCALE), (-SCALE, -SCALE)]
    while len(cosine)-1 < side:
        half = [(isqrt((SCALE+lo)*SCALE//2), ceilroot(ceildiv((SCALE+hi)*SCALE, 2)))
                for lo, hi in cosine]
        cosine = half + [(-hi, -lo) for lo, hi in reversed(half[:-1])]
    assert len(cosine)-1 == side
    sine_square = []
    for lo, hi in cosine:
        maximum = max(abs(lo), abs(hi))
        minimum = 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
        sine_square.append(((SCALE**2-maximum**2)//SCALE, ceildiv(SCALE**2-minimum**2, SCALE)))
    return [(SCALE-cosine[i][1], SCALE-cosine[i+1][0],
             min(sine_square[i][0], sine_square[i+1][0]),
             max(sine_square[i][1], sine_square[i+1][1])) for i in range(side)]


def positive_numerator(mass, x, y, z):
    # SCALE² times B² + s² - 1.  Each term is monotone in the cell coordinates.
    return mass*(2*SCALE+mass)+2*(2*SCALE+mass)*(x+y+z)+2*(x*y+x*z+y*z)


def integrals(side=128):
    cells = trigonometric_cells(side)
    small_mass = SCALE//2592
    lower = [0, 0, 0]
    upper = [0, 0, 0]
    for i, j, k in combinations_with_replacement(range(side), 3):
        weight = 1 if i == k else 3 if i == j or j == k else 6
        x, y, z = cells[i], cells[j], cells[k]
        sin_min = x[2]+y[2]+z[2]
        sin_max = x[3]+y[3]+z[3]
        for idx, mass in enumerate((0, small_mass)):
            rlo = positive_numerator(mass, x[0], y[0], z[0])//SCALE
            rhi = ceildiv(positive_numerator(mass, x[1], y[1], z[1]), SCALE)
            low = (rlo*SCALE)//ceilroot(rlo*rlo+4*SCALE*sin_max)
            high = min(SCALE, ceildiv(rhi*SCALE, isqrt(rhi*rhi+4*SCALE*sin_min)))
            lower[idx] += weight*low
            upper[idx] += weight*high
            if idx == 0:
                derivative_bottom = rlo*rlo+4*SCALE*sin_min
            else:
                derivative_top = rhi*rhi+4*SCALE*sin_max
        # Integrate mass times h'(m) over the unit mass parameter on each box.
        blo = SCALE+x[0]+y[0]+z[0]
        bhi = SCALE+small_mass+x[1]+y[1]+z[1]
        nlo = 8*SCALE*blo*sin_min*small_mass
        nhi = 8*SCALE*bhi*sin_max*small_mass
        low = nlo//(derivative_top*ceilroot(derivative_top))
        high = min(SCALE, ceildiv(nhi, derivative_bottom*isqrt(derivative_bottom))) if derivative_bottom else SCALE
        lower[2] += weight*low
        upper[2] += weight*high
    return [(Fraction(lo, side**3*SCALE), Fraction(hi, side**3*SCALE))
            for lo, hi in zip(lower, upper)]


def run():
    values = integrals()
    for lo, hi in values[:2]:
        assert Fraction(2364, 1000) < Fraction(17, 4)-2*hi**2 < Fraction(17, 4)-2*lo**2 < Fraction(2378, 1000)
    lo, hi = values[2]
    difference = (2*lo*(values[0][0]+values[1][0]), 2*hi*(values[0][1]+values[1][1]))
    conservative = (difference[0].numerator*10**6//difference[0].denominator,
                    ceildiv(difference[1].numerator*10**6, difference[1].denominator))
    assert conservative == (64, 88)
    print("Both limiting coefficients in (2364/1000, 2378/1000).")
    print("Massless minus positive coefficient in [%d, %d] / 10^6." % conservative)


if __name__ == "__main__":
    run()
