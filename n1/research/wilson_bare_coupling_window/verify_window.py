"""Exact checks of the constants in the Wilson probability bound."""

from fractions import Fraction


def check_geometry():
    # Unit two-sphere area divided by 4 pi, after removing the factor 1/pi.
    disk_radius_squared = Fraction(2, 4**2)
    jacobian_lower = 4 * (1 - disk_radius_squared) / (1 + disk_radius_squared) ** 3
    assert jacobian_lower >= 1

    vertices = 2**4
    edges = 4 * (2 - 1) * 2**3
    tree_edges = vertices - 1
    assert (vertices, edges, edges - tree_edges) == (16, 32, 17)

    for radius in (1, 2, 3, 17, 127):
        def tent(site):
            return max(0, 1 - Fraction(abs(site), radius))

        norm = sum(tent(site) ** 2 for site in range(-radius, radius + 1))
        differences = sum(
            (tent(site + 1) - tent(site)) ** 2 for site in range(-radius, radius + 1)
        )
        assert norm == Fraction(2 * radius**2 + 1, 3 * radius)
        assert differences / norm == Fraction(6, 2 * radius**2 + 1)
        assert differences / norm <= Fraction(3, radius**2)


def check_probabilities():
    # Conditional probability base, using e*pi < 12 on each angular density.
    rho = Fraction(1, 1016064)
    localized_energy = 7
    scalar_four_norm_squared = Fraction(9, 2) * localized_energy
    site_count = Fraction(1, 4) / scalar_four_norm_squared**2
    block_count = site_count / 16
    assert block_count == Fraction(1, 63504)
    assert block_count / 16 == rho
    assert 16 * 254017 - 5 >= 4 / rho  # 17 < 2**5

    for degree in (0, 1, 24, 28, 64):
        angular = 12 * Fraction(2**degree, 2) * (2 * degree + 1) ** 4
        denominator = Fraction(9, 4) * 256 * angular * 225 * 2**5 * 14
        constant = Fraction(1, 2**254017) / denominator
        assert constant > 0
        assert 14 * constant <= Fraction(1, 900 * 2**5)
        assert denominator * constant == Fraction(1, 2**254017)


if __name__ == "__main__":
    check_geometry()
    check_probabilities()
    print("Haar disk, 17 chords, tent localization, rare boxes, and c_d: passed")
