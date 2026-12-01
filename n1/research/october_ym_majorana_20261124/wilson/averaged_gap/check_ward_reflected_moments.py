"""Rational checks for reflected Ward envelopes on the original time geometry."""

from fractions import Fraction
from math import ceil

from ward_reflected_moment_bounds import enclose, hermite_coefficients


def check_interpolation():
    tests = 0
    nodes = (Fraction(4, 5), Fraction(1), Fraction(6, 5), Fraction(3, 2))
    for d in range(1, len(nodes) + 1):
        for horizon in (30, 39):
            shapes = []
            for k in (7, 8, 9):
                polynomials = {}
                for r in (d - 1, d):
                    powers = [*range(2 * d - r), *range(horizon - r + 1, horizon + 1)]
                    coeffs = hermite_coefficients(powers, k, nodes[:d])
                    for x in nodes[:d]:
                        assert sum(c * x**j for j, c in zip(powers, coeffs)) == x**k
                        assert sum(j * c * x**j for j, c in zip(powers, coeffs)) == k * x**k
                    for x in [Fraction(i, 12) for i in range(32)] + [Fraction(8)]:
                        delta = x**k - sum(c * x**j for j, c in zip(powers, coeffs))
                        assert (-1)**r * delta >= 0
                        tests += 1
                    polynomials[r % 2] = dict(zip(powers, coeffs))
                lower, upper = polynomials[0], polynomials[1]
                width = {j: upper.get(j, 0) - lower.get(j, 0) for j in upper.keys() | lower.keys()}
                assert width[0] > 0
                shapes.append({j: c / width[0] for j, c in width.items()})
            assert shapes[0] == shapes[1] == shapes[2]
    return tests


def model(period, swap, q, nodes, noise):
    # Rank-one real Gram matrices in the electric and magnetic source plane.
    amplitudes = ((1, 3), (2, 1))
    def row(spin, time):
        result = [0, 0, 0]
        for direction, lag in ((spin, time), (1 - spin, period - time)):
            electric, magnetic = amplitudes[direction ^ swap]
            for i, a in enumerate((electric, magnetic, electric + magnetic)):
                result[i] += a**2 * q**lag
        return result

    moments = [[[(x - noise, x + noise) for x in row(spin, 3 + j)]
                for j in range(len(nodes) + 1)] for spin in range(2)]
    t = period // 3
    def full_and_electric_slope(spin):
        fa = row(spin, t - 1)[2]
        fb = row(spin, t + 1)[2]
        # Re(E,full)=(full+EE-BB)/2, evaluated directly from transition amplitudes.
        mixed = []
        for lag in (t - 1, t + 1):
            mixed.append(sum(amplitudes[direction ^ swap][0] * sum(amplitudes[direction ^ swap]) * q**s
                             for direction, s in ((spin, lag), (1-spin, period-lag))))
        return row(spin, t)[2], (fb - fa) / 2, (mixed[1] - mixed[0]) / 2
    plus, minus = map(full_and_electric_slope, (0, 1))
    actual = (2 * (plus[1] * minus[2] - minus[1] * plus[2]),
              -2 * (plus[0] * minus[2] + minus[0] * plus[2]))
    bounds = enclose(period, nodes, moments)
    assert all(lo <= value <= hi for (lo, hi), value in zip(bounds, actual))
    return bounds, actual


def main():
    polynomials = check_interpolation()
    examples = 0
    signs = set()
    for period in (36, 39, 60):
        for swap in (0, 1):
            q = Fraction(4, 5)
            for nodes in ((q, 1/q), (q + Fraction(1, 10000), 1/q), (Fraction(1),)):
                for noise in (0, Fraction(1, 10**10)):
                    bounds, actual = model(period, swap, q, nodes, noise)
                    if nodes == (q, 1/q) and noise == 0:
                        assert all(lo == hi == value for (lo, hi), value in zip(bounds, actual))
                    if len(nodes) == 2:
                        assert all(lo > 0 or hi < 0 for lo, hi in bounds)
                        signs.add(actual[0] > 0)
                    examples += 1
    assert signs == {False, True}
    # Rigorous coarse physical inputs for m=1/2592, no measured short moments.
    price = 288 * 2592
    q = Fraction(2592, 2593)
    moments = [[[[0, price * q**lag] for _ in range(3)] for lag in (3, 4, 5)]
               for _ in range(2)]
    physical = enclose(36, (q, 1/q), moments)
    assert all(lo < 0 < hi for lo, hi in physical)
    print(f"{polynomials} pointwise inequalities; {examples} folded Ward fits; both numerator signs.")
    print("N=36 original positive-mass upper bounds alone, outward integer intervals:",
          [(int(lo // 1), ceil(hi)) for lo, hi in physical])


if __name__ == "__main__":
    main()
