"""Exact odd-lag interpolation of a kinetic current column at an integer cut."""

from fractions import Fraction as F
from itertools import product
from math import comb


def multiply(left, right):
    out = {}
    for i, a in left.items():
        for j, b in right.items():
            out[i+j] = out.get(i+j, F(0)) + a*b
    return out


def interpolate(degree):
    # These polynomials in x = exp(-z) give cosh(z) and -sinh(z)^2.
    term = {-1: F(1, 2), 1: F(1, 2)}
    ratio = {-2: F(-1, 4), 0: F(1, 2), 2: F(-1, 4)}
    result = {}
    for n in range(degree + 1):
        multiplier = F(comb(2*n, n), 4**n)
        for k, weight in term.items():
            result[k] = result.get(k, F(0)) + multiplier*weight
        term = multiply(term, ratio)
    return result


def matrix_pairing(matrix):
    return sum(entry*entry for row in matrix for entry in row)


def run():
    # The eigenvalues of T are the squares of these rational numbers.
    roots = (F(4, 5), F(7, 8))
    current = ((F(1), F(2)), (F(-3), F(1)))
    polar = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    period, cut = 180, 60

    def column(lag):
        return [[sum(polar[h][r]*roots[r]**(period-lag-2)*current[r][i]
                     * roots[i]**(lag-2) for r in range(2))
                 for i in range(2)] for h in range(2)]

    center = column(cut)
    norm = matrix_pairing(center)
    for degree in (0, 1, 3, 6, 12, 20):
        q = interpolate(degree)
        assert all(k % 2 and abs(k) <= 2*degree+1 for k in q)
        assert sum(abs(weight) for weight in q.values()) <= degree+1
        assert sum(q.values()) == 1
        neighbors = {k: column(cut+k) for k in q}
        recovered = [[sum(weight*neighbors[k][h][i] for k, weight in q.items())
                      for i in range(2)] for h in range(2)]
        residual = [[center[h][i]-recovered[h][i] for i in range(2)] for h in range(2)]
        spectral_error = F(0)
        largest_remainder = F(0)
        for r, i in product(range(2), repeat=2):
            x = roots[i] / roots[r]
            radius = ((x-1/x)/2)**2
            e = abs(1-sum(weight*x**k for k, weight in q.items()))
            bound = (x+1/x)/2*radius**(degree+1)/(1-radius)
            assert e <= bound
            largest_remainder = max(largest_remainder, bound)
            spectral_error += (roots[r]**(period-cut-2)*current[r][i]
                               * roots[i]**(cut-2)*e)**2
        assert matrix_pairing(residual) == spectral_error <= norm*largest_remainder**2
        # Keep one Fourier row after the common polar rotation.
        assert sum(entry*entry for entry in residual[0]) <= spectral_error
    return 6


if __name__ == "__main__":
    print("Exact integer-cut Fourier interpolation degrees:", run())
