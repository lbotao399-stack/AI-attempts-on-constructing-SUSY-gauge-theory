"""Exact one-site pressure stencil and original Wilson–Majorana cofactor control."""

import importlib.util
from pathlib import Path

import sympy as sp


# The source fixture is pinned in pressure_stencil.md (original 24-component matrix).
source = Path(__file__).resolve().parents[2] / "november_majorana_transfer_20261201" / "verify_majorana_saturation.py"
spec = importlib.util.spec_from_file_location("ordinary_wilson_fixture", source)
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def source_polynomial(spatial, temporal, m, s):
    """One marked time/site. Seven exact rational values recover all six degrees."""
    ordinates = []
    for shift in range(7):
        matrix, charge = fixture.wilson(spatial, temporal, [m + shift, m])
        ordinates.append((shift, fixture.oriented(matrix, charge)))
    return sp.interpolate(ordinates, s).expand()


def pf_first_cofactor(matrix, charge):
    """Independent alternating-minor first derivative, valid at Pfaffian zeros."""
    total = sp.S.Zero
    for row in range(12):
        for col in range(row + 1, 12):
            mark = charge[row, col]
            if mark:
                keep = [k for k in range(matrix.rows) if k not in (row, col)]
                total += (-1) ** (row + col + 1) * mark * fixture.pfaffian(matrix.extract(keep, keep))
    return sp.cancel(total / fixture.pfaffian(charge))


def main():
    s = sp.Symbol("s", real=True)
    root_five = sp.sqrt(5)
    nodes = [sp.S.One, (1 + root_five)/4, (root_five - 1)/4]
    weights = [sp.Rational(1, 10), (2*root_five - 6)/5, (2*root_five + 6)/5]
    mass = sp.Rational(-1, 2592)
    radius = (1 + mass)/16

    def stencil(poly):
        return sp.expand(sum(w*(poly.subs(s, radius*x)-poly.subs(s, -radius*x))
                             for x, w in zip(nodes, weights))/radius)

    for degree in range(7):
        assert stencil(s**degree) == int(degree == 1)
    assert sp.simplify(2*sum(abs(w) for w in weights)) == 5
    t5 = sp.chebyshevt(5, s/radius)
    assert [sp.simplify(t5.subs(s, radius*x)) for x in nodes] == [1, -1, 1]
    assert stencil(t5) == 5/radius

    plain = [[sp.eye(3)] * 3 for _ in range(2)]
    curved = [plain[0], [fixture.rotation(1,1,0,0), fixture.rotation(1,0,1,0), sp.eye(3)]]
    assert curved[1][0] * curved[1][1] != curved[1][1] * curved[1][0]
    temporal = [sp.eye(3)] * 2
    # Fundamental lifts (1+i sigma_1)/sqrt(2) and (1+i sigma_2)/sqrt(2)
    # have commutator half-trace 1/2. The gauge insertion is on time 1.
    gauge_values = [0, sp.Rational(1, 2)]
    polynomials, derivatives = [], []
    for spatial in (plain, curved):
        polynomial = source_polynomial(spatial, temporal, mass, s)
        matrix, charge = fixture.wilson(spatial, temporal, [mass] * 2)
        derivative = pf_first_cofactor(matrix, charge)
        assert stencil(polynomial) == derivative
        assert sp.Poly(polynomial, s).degree() == 6
        polynomials.append(polynomial)
        derivatives.append(derivative)

    # Arithmetic two-background quadrature under common unnormalized weights.
    # It evaluates neither a Haar integral nor the sign of the physical witness.
    z0 = sum(p.subs(s, 0) for p in polynomials)
    ordinary = sum(polynomials)/z0
    marked = sum(g*p for g, p in zip(gauge_values, polynomials))/z0
    center = marked.subs(s, 0)
    t = sp.Rational(1, 16)
    ratio = ordinary + t*marked
    centered_nodes = sp.expand((ratio-ordinary*ratio.subs(s,0))/t)
    target = sum((g-center)*d for g,d in zip(gauge_values, derivatives))/z0
    assert sp.simplify(stencil(centered_nodes) - target) == 0
    assert target != 0 and centered_nodes.subs(s, 0) == 0

    singular_temporal = [sp.eye(3), fixture.rotation(0,1,0,0)]
    zero_matrix, zero_charge = fixture.wilson(plain, singular_temporal, [0,0])
    p_zero = source_polynomial(plain, singular_temporal, 0, s)
    assert p_zero.subs(s, 0) == 0
    assert stencil(p_zero) == pf_first_cofactor(zero_matrix, zero_charge) == 0
    assert sp.Poly(p_zero, s).degree() == 6

    L = sp.Rational(17,16)**6
    assert L*sp.Rational(9,8) < 2
    # exp(1/8) < 8/7 by its power series.
    assert L*sp.Rational(8,7) < 2
    print("PASS  degree 0..6, optimal 5/r stencil, affine and exponential logarithm margins")
    print("PASS  two 24-component temporal-AP Wilson Pfaffians and independent first-minor sums")
    print("PASS  two-background separated source and effective-gauge-pressure subtraction")
    print("PASS  exact singular Wilson Pfaffian, zero first coefficient, surviving degree six")


if __name__ == "__main__":
    main()
