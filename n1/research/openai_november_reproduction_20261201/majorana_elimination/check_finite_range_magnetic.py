"""Exact fourth-order spatial filters and full magnetic spectral-error bounds."""
from fractions import Fraction as Q
from math import comb, prod
from pathlib import Path
from runpy import run_path

resolvent = run_path(str(Path(__file__).with_name('check_magnetic_row_resolvent.py')))


def multiply(left, right):
    result = [Q(0)] * (len(left) + len(right) - 1)
    for j, a in enumerate(left):
        for k, b in enumerate(right):
            result[j+k] += a*b
    return result


def reference_residual(degree):
    # z=x/6. Residues of the rational function integral z^(s+1) r(z) dz
    # impose the exact normal equations at s=2,...,degree.
    indices = [0, *range(2, degree+1)]
    normalization = prod(Q(-j, j+2) for j in indices[1:])
    coefficients = [Q(0)] * (degree+1)
    for j in indices:
        coefficients[j] = (normalization * prod(-2-j-k for k in indices[1:])
                           / prod(k-j for k in indices if k != j))
    assert coefficients[:2] == [1, 0]
    for j in indices[1:]:
        assert sum(v/(k+j+2) for k, v in enumerate(coefficients)) == 0
    square = multiply(coefficients, coefficients)
    assert 36*sum(v/(k+2) for k, v in enumerate(square)) == Q(
        648, (degree+1)**2*(degree+2)**2)
    return coefficients


def common_residual(degree, taper_degree):
    taper = [Q((-1)**k * comb(taper_degree, k)) for k in range(taper_degree+1)]
    taper = multiply(taper, [1, taper_degree])
    return multiply(taper, reference_residual(degree-taper_degree-1))


def bernstein_bound(coefficients, subdivisions):
    degree = len(coefficients)-1
    pieces = [[sum(v*Q(comb(k, j), comb(degree, j))
                   for j, v in enumerate(coefficients[:k+1]))
               for k in range(degree+1)]]
    for _ in range(subdivisions):
        halves = []
        for row in pieces:
            left, right = [row[0]], [row[-1]]
            while len(row) > 1:
                row = [(a+b)/2 for a, b in zip(row, row[1:])]
                left.append(row[0])
                right.append(row[-1])
            halves.extend((left, list(reversed(right))))
        pieces = halves
    return max(abs(value) for row in pieces for value in row)


def squared_spectral_error(mass, residual, uniform_bound, mixed, tail):
    # z=x/6=(6-S)/12; translate the polynomial to powers of the spatial sum S.
    square = multiply(residual, residual)
    shifted = [sum(a * comb(k, j) * (-1)**j * Q(6**(k-j), 12**k)
                   for k, a in enumerate(square) if k >= j)
               for j in range(len(square))]
    coefficients = [sum(value*mixed[q+j] for j, value in enumerate(shifted))
                    for q in range(58)]
    lower = Q(0)
    for value in reversed(coefficients):
        lower = (lower + value)/(8+2*mass)
    lower *= Q(9, 8**640)
    upper = lower + (uniform_bound**2 * 72/(1+mass)
                     * (tail + (6/(8+2*mass))**58))
    return lower, upper


def main():
    degrees = ((8, 2), (16, 2), (32, 3))
    mixed, tail = resolvent['coefficients'](640, 58+2*max(d for d, _ in degrees))
    # For these mass-independent filters the largest error on the cap is at
    # the negative endpoint, by the explicit positive limiting measure.
    mass = Q(-1, 2592)
    expected = {8: (34450, 34466), 16: (2578, 2594), 32: (178, 194)}
    for degree, taper_degree in degrees:
        r = common_residual(degree, taper_degree)
        assert len(r) == degree+1 and r[:2] == [1, 0]
        bound = bernstein_bound(r, 5)
        low, high = squared_spectral_error(mass, r, bound, mixed, tail)
        assert 0 < low <= high
        band = (int(100000*low), -((-100000*high)//1))
        assert bound == 1 and band == expected[degree]
        print(f'degree {degree}: 10^5 times limiting squared error in {band}; '
              f'certified residual supremum at most {bound}')


if __name__ == '__main__':
    main()
