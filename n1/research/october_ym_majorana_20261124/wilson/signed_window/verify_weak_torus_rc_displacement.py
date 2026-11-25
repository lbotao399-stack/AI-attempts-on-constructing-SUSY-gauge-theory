"""Certified continuum coefficient of the weak-torus PR 75 zero at theta=1/3."""

from itertools import product

from mpmath import iv


def finite_mode_sums(cutoff):
    shells = {}
    for mode in product(range(-cutoff, cutoff + 1), repeat=3):
        squared_radius = sum(component**2 for component in mode)
        if squared_radius == 0:
            continue
        count, fourth_powers = shells.get(squared_radius, (0, 0))
        shells[squared_radius] = (
            count + 1,
            fourth_powers + sum(component**4 for component in mode),
        )

    two_pi = 2 * iv.pi
    denominator = iv.mpf(3) / 2
    numerator = iv.mpf(0)
    for squared_radius, (count, fourth_powers) in shells.items():
        radius = two_pi * iv.sqrt(squared_radius)
        thermal_weight = 2 * radius * (
            iv.exp(-2 * radius / 3) + iv.exp(-4 * radius / 3)
        ) / (1 - iv.exp(-2 * radius))
        denominator += count * thermal_weight
        numerator += thermal_weight * two_pi**4 * (
            count * squared_radius**2 + fourth_powers
        )
    return denominator, numerator


def positive_tail(shell, power, coefficient):
    # Subsequent terms increase in polynomial factor by less than two.
    assert (shell + 1)**power < 2 * shell**power
    upper = iv.mpf(25) * coefficient * shell**power / (24 * 50**shell)
    return iv.mpf([0, upper.b])


def main():
    iv.dps = 45
    cutoff = 18
    denominator, numerator = finite_mode_sums(cutoff)
    denominator += positive_tail(cutoff + 1, 3, 2_000)
    numerator += positive_tail(cutoff + 1, 7, 80_000_000)
    displacement = -numerator / (8 * denominator)
    assert iv.mpf('-768.948026678251') < displacement
    assert displacement < iv.mpf('-768.948026678250')
    print('N^4 times the limiting weak-torus bare-mass displacement:', displacement)


if __name__ == '__main__':
    main()
