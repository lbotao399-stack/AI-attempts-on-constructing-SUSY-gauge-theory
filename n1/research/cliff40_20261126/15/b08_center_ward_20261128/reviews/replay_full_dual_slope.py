"""Use both complete dual orbits to bound the fixed-bare-odds physical mass slope."""
from fractions import Fraction as F
import json

from replay_projective_odds import Jet, RECEIPTS, projective, read_field
from replay_bond import sqrt_upper
from replay_heavy_orbit import center_error, enclose
from replay_mass_curve import add, cross, evaluate, minus, mul_const, read_duals
from replay_transverse_cap import coefficients, value


def mass_box(mass_cell, fields):
    jets = []
    for order in (0, 1):
        rows = [[enclose(v, radius[order]) for v in evaluate(curve, mass_cell, bool(order))]
                for curve, radius in fields]
        if order == 0:
            numerator = coefficients(*rows, 4)
            denominator = coefficients(*rows, 0)
        for row in rows:
            jets.extend(Jet(v) for v in row[2:6])
    return numerator, denominator, projective(jets).value


def branch_factor(numerator, denominator, strip, orientation):
    left, right = strip
    assert mul_const(value(numerator, (left, left)), orientation)[1] < 0
    assert mul_const(value(numerator, (right, right)), orientation)[0] > 0
    derivative = add(numerator[1], mul_const(cross(numerator[2], strip), 2))
    slope = mul_const(derivative, orientation)[0]
    det = value(denominator, strip)
    assert slope > 0 and det[0] > 0
    return 2592 * left * slope / det[1]


def main():
    meta = json.loads((RECEIPTS / 'heavy_orbit_rows.json').read_text())
    prices = json.loads((RECEIPTS / 'surface_prices.json').read_text())
    fields = []
    for identity, label, curve_file, dual_file in [
        ((39, 16000322, 0, 8), '39c8', 'complete_cold39.xz', 'cold39_eight_duals.xz'),
        ((39, 17102100, 0, 48), '39c48', 'cold39_fortyeight.xz', 'cold39_fortyeight_duals.xz'),
    ]:
        digest = meta[label]['field']
        curve, _ = read_field(RECEIPTS / curve_file, identity, digest, read_duals(RECEIPTS / dual_file))
        radii = [center_error(prices, identity, digest, bound)
                 for bound in (576 * 1024, F(576 * 1024**2, 2592))]
        fields.append((curve, radii))

    for i in range(512):
        cell = F(i, 256) - 1, F(i + 1, 256) - 1
        p, det, invariant = mass_box(cell, fields)
        assert 19 < 10**45 * invariant[0] <= 10**45 * invariant[1] < 24
        first = branch_factor(p, det, (F(15, 100), F(17, 100)), 1)
        second = branch_factor(p, det, (F(154, 100), F(159, 100)), -1)
        a, b, c = p
        ac = cross(a, c)
        discriminant = minus(cross(b, b), mul_const(ac, 4))
        assert ac[0] > 0 and discriminant[0] > 0
        # The derivative of log(u_plus/u_minus) is independent of both Pfaffians.
        separation = invariant[0] / (ac[1] * sqrt_upper(discriminant[1]))
        assert separation / (1 / first + 1 / second) > F(1, 23)
    print('78 primal/dual origin pairs, 512 mass cells: a fixed-bare-odds slope exceeds 1/23.')


if __name__ == '__main__':
    main()
