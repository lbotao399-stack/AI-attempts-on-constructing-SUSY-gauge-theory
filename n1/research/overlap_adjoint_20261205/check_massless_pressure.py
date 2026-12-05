"""Exact radial interpolation and physical plaquette-word checks."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod


def interpolation():
    # Translate the whole grid by the same parameter, as in the radial proof.
    for degree in range(1, 12):
        for offset in (Fraction(0), Fraction(3, 7), Fraction(1)):
            nodes = [Fraction(1, 2) + (i + offset) / (2 * (degree + 1))
                     for i in range(degree + 1)]
            weights = []
            for i, node in enumerate(nodes):
                weights.append(prod(-other / (node - other)
                                    for j, other in enumerate(nodes) if j != i))
                limit = Fraction((2 * (degree + 1))**degree,
                                 factorial(i) * factorial(degree-i))
                assert abs(weights[-1]) <= limit
            assert sum(map(abs, weights)) <= 24**degree
            for power in range(degree + 1):
                assert sum(w * x**power for w, x in zip(weights, nodes)) == int(power == 0)
    for volume in (1, 4**4, 6**4):
        degree = 32 * volume
        assert degree + 1 <= 2**(6 * volume)
        assert 60 * volume - 3 * degree <= -12 * volume - 1
        assert 12 * volume + 2 + 6 * volume + 160 * volume <= 180 * volume
    print("33 shifted interpolation grids and the pressure loss bounds passed.")


def gauge_words(size, flux):
    # Represent diag(exp(i*u),exp(-i*u)) J^j with J=i*sigma_1.
    # The phase u is an integer flux angle and an independent multiple of alpha.
    def multiply(left, right):
        a, c, j = left
        b, d, k = right
        sign = (-1)**j
        return (a + sign*b) % size**2, c + sign*d, (j+k) % 4

    def inverse(word):
        a, c, j = word
        sign = (-1)**j
        return -sign*a % size**2, -sign*c, (-j) % 4

    def link(x, mu):
        angle = 0
        if flux:
            if mu in (1, 3):
                angle = x[mu-1]
            elif x[mu] == size-1:
                angle = -size*x[mu+1]
        modulation = (-1)**x[3] if mu == 0 else 0
        seam = int(not flux and mu == 3 and x[3] == size-1)
        return angle % size**2, modulation, seam

    def step(x, mu):
        y = list(x)
        y[mu] = (y[mu] + 1) % size
        return y

    count = 0
    for x in product(range(size), repeat=4):
        for mu, nu in combinations(range(4), 2):
            p = multiply(link(x, mu), link(step(x, mu), nu))
            p = multiply(p, inverse(link(step(x, nu), mu)))
            p = multiply(p, inverse(link(x, nu)))
            angle = int(flux and (mu, nu) in ((0, 1), (2, 3)))
            modulation = 0
            if (mu, nu) == (0, 3) and (flux or x[3] < size-1):
                modulation = 2 * (-1)**x[3]
            assert p == (angle, modulation, 0)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    interpolation()
    count = sum(gauge_words(size, flux) for size in (4, 6)
                for flux in (False, True))
    print(f"{count} thermal-normalizer and flux-family plaquettes verified exactly.")
