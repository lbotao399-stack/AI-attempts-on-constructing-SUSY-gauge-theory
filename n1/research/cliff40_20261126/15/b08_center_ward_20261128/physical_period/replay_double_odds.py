"""Certify both odds crossings of the two complete period-39 cold orbits."""
import json
from fractions import Fraction as F
from pathlib import Path

from replay_heavy_orbit import (
    center_error, enclose, load_field, mass_coefficients, matched_price, resultant,
)
from replay_mass_curve import add, cross, evaluate, mul_const
from replay_transverse_cap import coefficients, curve, value

ROOT = Path(__file__).resolve().parent


def main():
    heavy = json.loads((ROOT / 'heavy_orbit_rows.json').read_text())
    prices = json.loads((ROOT / 'surface_prices.json').read_text())
    curves = []
    heavy_rows = []
    for key, identity, filename in [
        ('39c8', (39, 16000322, 0, 8), 'complete_cold39.xz'),
        ('39c48', (39, 17102100, 0, 48), 'cold39_fortyeight.xz'),
    ]:
        digest = heavy[key]['field']
        curves.append((curve(ROOT / filename, identity, digest),
                       center_error(prices, identity, digest, 576 * 1024)))
        heavy_rows.append(load_field(heavy[key], matched_price(prices, identity, digest),
                                     identity, center_error(prices, identity, digest, 288 * 39)))
    lower, upper = resultant(*mass_coefficients(*heavy_rows))
    assert -20505 < 10**34 * lower <= 10**34 * upper < -20504

    scale = 10**18
    for cell_index in range(32):
        cell = F(cell_index, 16) - 1, F(cell_index + 1, 16) - 1
        rows = [[enclose(entry, radius) for entry in evaluate(field, cell)]
                for field, radius in curves]
        numerator = coefficients(*rows, 4)
        denominator = coefficients(*rows, 0)
        assert numerator[0][1] < 0 and numerator[2][1] < 0
        for strip, left_sign, left_margin, right_margin, slope, det in [
            ((F(1, 10), F(3, 10)), -1, 4200, 9300, 59800, 134000),
            ((F(3, 2), F(2)), 1, 3700, 41800, 68000, 541000),
        ]:
            left = value(numerator, (strip[0],) * 2)
            right = value(numerator, (strip[1],) * 2)
            derivative = add(numerator[1], mul_const(cross(numerator[2], strip), 2))
            assert scale * mul_const(left, left_sign)[0] > left_margin
            assert scale * mul_const(right, -left_sign)[0] > right_margin
            assert scale * mul_const(derivative, -left_sign)[0] > slope
            assert scale * value(denominator, strip)[0] > det
    print('39 origins per field, 32 mass cells, two distinct simple odds zeros and positive determinants.')


if __name__ == '__main__':
    main()
