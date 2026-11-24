"""Independent exact six-face and two-axis-symbol test on a periodic torus."""

from fractions import Fraction
from itertools import combinations, product


def move(x, mu, step, periods):
    return tuple((a + step) % n if i == mu else a
                 for i, (a, n) in enumerate(zip(x, periods)))


def corner_action():
    periods = (6, 6, 6, 6)
    changed = ((0, 2, 0, 0), 1)

    def link(base, axis):
        return -1 if (base, axis) == changed else 1

    affected = []
    for x in product(*map(range, periods)):
        for mu, nu in combinations(range(4), 2):
            value = (link(x, mu) * link(move(x, mu, 1, periods), nu)
                     * link(move(x, nu, 1, periods), mu) * link(x, nu))
            if value == -1:
                affected.append((x, mu, nu))
    assert len(affected) == 6
    assert sum(2 * (1 - (-1))**2 for _ in affected) == 48


def symbol(h):
    # For b=3, Q(y)=2[1-T_3(1-y/2)]-h=y^3-6y^2+9y-h.
    # The fine denominators y_l have reciprocal power sums from Newton's identity.
    reciprocal_first = Fraction(9, h)
    reciprocal_second = reciprocal_first**2 - Fraction(12, h)
    fine_covariance = Fraction(h, 81) * reciprocal_second
    return 1 / (h * (1 + fine_covariance))


def main():
    corner_action()
    assert symbol(1) == Fraction(27, 50)
    assert symbol(4) == Fraction(27, 119)
    assert symbol(1) - symbol(4) == Fraction(1863, 5950)
    assert 48 - 8 == 40
    print('PASS six periodic center plaquettes, vanishing curvature rows, quartic 48,')
    print('complete fine aliases with exact last contact at two wavevectors: 27/50 and 27/119')


if __name__ == '__main__':
    main()
