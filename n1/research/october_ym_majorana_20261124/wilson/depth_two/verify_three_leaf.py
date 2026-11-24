"""Check leaf multiplicities, sphere convolution and fractional-moment integral."""
from fractions import Fraction
from itertools import product
from collections import Counter


def main():
    usage = Counter()
    for end in product(range(3), repeat=4):
        at = [0] * 4
        for direction, count in enumerate(end):
            for _ in range(count):
                at[direction] += 1
                usage[tuple(at)] += 1
    leaves = [site for site, count in usage.items() if count == 1]
    assert len(leaves) == 27 and all(site[3] == 2 for site in leaves)
    for radius in (Fraction(1, 5), Fraction(1), Fraction(3, 2), Fraction(7)):
        potential = (1 + radius - abs(1 - radius)) / (2 * radius)
        assert potential == min(1, 1 / radius)
    for p in (Fraction(1, 50), Fraction(1, 20), Fraction(1, 4)):
        # Both power integrals expressed in units of the crossover scale.
        assert p / (Fraction(1, 2) - p) + 1 == 1 / (1 - 2 * p)
    assert Fraction(1, 6 * 209952) * 2 < Fraction(1, 4)
    assert 18 * Fraction(1, 20) - (1 - 2 * Fraction(1, 20)) == 0
    print('PASS: all 81 subcells, 27 single-use leaf edges, sphere integral, '
          'min-max and the inverse-moment crossover powers.')


if __name__ == '__main__':
    main()
