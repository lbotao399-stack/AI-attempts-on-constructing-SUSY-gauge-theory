"""Check the shooting-disk costs and finite-jet error constants in exact arithmetic."""

from fractions import Fraction as F


def costs(radius, forcing):
    pulse = F(1, 128)
    pair_radius = 2 * radius
    activity_norm = pulse * pair_radius / (1 - pair_radius)
    activity_lipschitz = 2 * pulse / (1 - pair_radius)**2
    scalar_norm = F(10, 17) * (forcing + activity_norm + pulse * radius**2)
    scalar_lipschitz = F(10, 17) * (activity_lipschitz + 2 * pulse * radius)
    return activity_norm, scalar_norm, activity_lipschitz, scalar_lipschitz


def main():
    weight_comparison = F(10, 17) / (1 - F(10, 17) / 32)
    assert weight_comparison == F(160, 267)
    for radius, forcing, expected in (
        (F(1, 16), F(267, 2560), (F(1, 896), F(120931, 1949696), F(1, 49), F(5365, 426496))),
        (F(3, 8), F(3, 5), (F(3, 128), F(25581, 69632), F(1, 4), F(655, 4352))),
    ):
        bounds = costs(radius, forcing)
        assert bounds == expected
        assert max(bounds[:2]) < radius and max(bounds[2:]) < 1
    assert weight_comparison * F(267, 2560) == F(1, 16)
    assert F(267, 2560) * 64 == F(267, 40)
    assert F(3, 5) * 64 == F(192, 5)
    assert F(1, 128) / (1 - F(3, 4)) / (1 - F(1, 4)) == F(1, 24)
    print('Both invariant balls, both contractions, the aperture ratios, and the finite-jet error pass.')


if __name__ == '__main__':
    main()
