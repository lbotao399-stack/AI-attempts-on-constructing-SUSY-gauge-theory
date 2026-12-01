#!/usr/bin/env python3
"""An explicit gauge-preserving finite-range SU(2) four-gluino contact.

Run: python -I -B n1/finite_range_contact.py
Optional full coefficient export:
    python -I -B n1/finite_range_contact.py --json-prefix /tmp/susy_contact

The action is -5/12 times the squared covariant forward curl of the
Majorana color current.  Its Wilson-transport completion is exactly gauge
invariant.  This program constructs every coefficient of its quartic
Taylor density and every coefficient of that density's variation under
the displayed finite plaquette free gluino transformation.

That variation is a CONTACT WARD INCREMENT, not the complete quartic Ward
tensor of the original reconstructed action.  The chosen finite charge
is not silently identified with the original R(k).  Gauge-link variation
of the full Wilson completion first contributes at field degree five.

Coefficients are Gaussian integers before the common factor -5/12.
The existing common adjoint metric factor <T0,T0> is stripped throughout;
no new color-metric normalization is chosen.  The rational certificates
use |Re c|+|Im c|, which bounds the ordinary complex modulus.  The exact
ordinary coefficient norms are also calculated.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import sympy as sp
from sympy.physics.matrices import msigma


GAMMA = tuple(
    sp.kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)
) + (sp.kronecker_product(msigma(1), sp.eye(2)),)
CHARGE = GAMMA[1] * GAMMA[3]
ORIGIN = (0, 0, 0, 0)
SCALE = Fraction(-5, 12)


def gaussian_integer(value):
    real, imaginary = sp.re(value), sp.im(value)
    assert real.is_Integer and imaginary.is_Integer
    return int(real), int(imaginary)


CURRENT = tuple(
    tuple(tuple(gaussian_integer((CHARGE * g)[i, j]) for j in range(4))
          for i in range(4))
    for g in GAMMA
)
BIVECTOR = {
    (mu, nu): tuple(
        tuple(gaussian_integer((-GAMMA[mu] * GAMMA[nu])[i, j])
              for j in range(4))
        for i in range(4)
    )
    for mu, nu in combinations(range(4), 2)
}


def epsilon(a, b, c):
    if len({a, b, c}) != 3:
        return 0
    order = (a, b, c)
    return (-1) ** sum(
        order[i] > order[j] for i in range(3) for j in range(i + 1, 3)
    )


def add_coefficient(left, right):
    return left[0] + right[0], left[1] + right[1]


def multiply_coefficient(left, right):
    return (
        left[0] * right[0] - left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def scale_coefficient(coefficient, factor):
    return coefficient[0] * factor, coefficient[1] * factor


def rational_absolute_bound(coefficient):
    return abs(coefficient[0]) + abs(coefficient[1])


def add_term(polynomial, monomial, coefficient):
    if coefficient == (0, 0):
        return
    coefficient = add_coefficient(
        polynomial.get(monomial, (0, 0)), coefficient
    )
    if coefficient == (0, 0):
        polynomial.pop(monomial, None)
    else:
        polynomial[monomial] = coefficient


def shifted_site(site, direction):
    result = list(site)
    result[direction] += 1
    return tuple(result)


def gluino(site, color, spin):
    return 0, site, color, spin


def parameter(spin):
    # Kind 1 orders the constant supersymmetry parameter after all gluinos.
    return 1, ORIGIN, 0, spin


def multiply_monomials(left, right):
    bosons_left, fermions_left = left
    bosons_right, fermions_right = right
    if set(fermions_left).intersection(fermions_right):
        return None, 0
    sign = (-1) ** sum(a > b for a in fermions_left for b in fermions_right)
    return (
        tuple(sorted(bosons_left + bosons_right)),
        tuple(sorted(fermions_left + fermions_right)),
    ), sign


def multiply(left, right):
    result = {}
    for monomial_left, coefficient_left in left.items():
        for monomial_right, coefficient_right in right.items():
            monomial, sign = multiply_monomials(monomial_left, monomial_right)
            if sign:
                add_term(
                    result,
                    monomial,
                    scale_coefficient(
                        multiply_coefficient(coefficient_left, coefficient_right),
                        sign,
                    ),
                )
    return result


def linear_combination(*terms):
    result = {}
    for factor, polynomial in terms:
        for monomial, coefficient in polynomial.items():
            add_term(result, monomial, scale_coefficient(coefficient, factor))
    return result


def translation_canonical(polynomial):
    """Combine identical translation orbits, retaining every exterior sign."""
    result = {}
    for (bosons, fermions), coefficient in polynomial.items():
        sites = [entry[0] for entry in bosons]
        sites += [entry[1] for entry in fermions if entry[0] == 0]
        anchor = min(sites)

        def shift(site):
            return tuple(a - b for a, b in zip(site, anchor))

        new_bosons = tuple((shift(site), mu, color) for site, mu, color in bosons)
        new_fermions = tuple(
            (kind, shift(site), color, spin) if kind == 0
            else (kind, site, color, spin)
            for kind, site, color, spin in fermions
        )
        # Subtracting one site preserves each lexicographic ordering.
        add_term(result, (new_bosons, new_fermions), coefficient)
    return result


def current(site, mu, color):
    """j_mu^a = (1/2) epsilon(b,a,c) chi_b^T C gamma_mu chi_c."""
    result = {}
    for b in range(3):
        for c in range(3):
            structure = epsilon(b, color, c)
            if not structure:
                continue
            for i in range(4):
                for j in range(4):
                    first, second = gluino(site, b, i), gluino(site, c, j)
                    if first >= second:
                        continue
                    # C gamma is symmetric.  The reversed color/spin term
                    # has the same exterior coefficient and cancels 1/2.
                    coefficient = scale_coefficient(CURRENT[mu][i][j], structure)
                    add_term(result, ((), (first, second)), coefficient)
    return result


def delta_gluino(site, color, spin):
    """-sum(mu<nu) gamma_mu gamma_nu (Delta_mu A_nu-Delta_nu A_mu) xi."""
    result = {}
    for (mu, nu), matrix in BIVECTOR.items():
        for xi in range(4):
            coefficient = matrix[spin][xi]
            for sign, base, direction in (
                (1, shifted_site(site, mu), nu),
                (-1, site, nu),
                (-1, shifted_site(site, nu), mu),
                (1, site, mu),
            ):
                add_term(
                    result,
                    (((base, direction, color),), (parameter(xi),)),
                    scale_coefficient(coefficient, sign),
                )
    return result


def vary_fermions(polynomial):
    """Even SUSY derivation; exterior multiplication moves xi to its slot."""
    result = {}
    cache = {}
    for (bosons, fermions), coefficient in polynomial.items():
        assert not bosons
        for position, field in enumerate(fermions):
            kind, site, color, spin = field
            assert kind == 0
            if field not in cache:
                cache[field] = delta_gluino(site, color, spin)
            before = (), fermions[:position]
            after = (), fermions[position + 1:]
            for inserted, factor in cache[field].items():
                first, sign_left = multiply_monomials(before, inserted)
                final, sign_right = multiply_monomials(first, after)
                if sign_left and sign_right:
                    add_term(
                        result,
                        final,
                        scale_coefficient(
                            multiply_coefficient(coefficient, factor),
                            sign_left * sign_right,
                        ),
                    )
    return result


def diameter(polynomial):
    result = 0
    for bosons, fermions in polynomial:
        sites = [entry[0] for entry in bosons]
        sites += [entry[1] for entry in fermions if entry[0] == 0]
        result = max(
            result,
            max(sum(abs(a - b) for a, b in zip(x, y)) for x in sites for y in sites),
        )
    return result


def norm_histogram(polynomial):
    return Counter(real * real + imaginary * imaginary
                   for real, imaginary in polynomial.values())


def exact_coefficient_norm(polynomial):
    return sp.Rational(5, 12) * sum(
        count * sp.sqrt(square) for square, count in norm_histogram(polynomial).items()
    )


def rational_certificate(polynomial):
    return Fraction(5, 12) * sum(
        rational_absolute_bound(coefficient) for coefficient in polynomial.values()
    )


def construct_contact_and_increment():
    action = {}
    factorized_increment = {}
    for mu, nu in combinations(range(4), 2):
        for color in range(3):
            curl = linear_combination(
                (1, current(shifted_site(ORIGIN, mu), nu, color)),
                (-1, current(ORIGIN, nu, color)),
                (-1, current(shifted_site(ORIGIN, nu), mu, color)),
                (1, current(ORIGIN, mu, color)),
            )
            action = linear_combination((1, action), (1, multiply(curl, curl)))
            # The current curl is Grassmann even; its square has variation
            # 2 curl * delta(curl).  This is an independent product check.
            factorized_increment = linear_combination(
                (1, factorized_increment),
                (2, multiply(curl, vary_fermions(curl))),
            )
    action = translation_canonical(action)
    increment = translation_canonical(vary_fermions(action))
    assert increment == translation_canonical(factorized_increment)
    assert len(action) == 822
    assert len(increment) == 60192
    assert diameter(action) == 2
    assert diameter(increment) == 3
    assert rational_certificate(action) == 1340
    assert sp.expand(exact_coefficient_norm(action)) == 700 + 320 * sp.sqrt(2)

    exact_per_parameter = (
        11360 + 6920 * sp.sqrt(2) + 400 * sp.sqrt(10)
        + 80 * sp.sqrt(5) + 40 * (sp.sqrt(26) + sp.sqrt(61) + sp.sqrt(85))
    )
    for xi in range(4):
        part = {
            monomial: coefficient
            for monomial, coefficient in increment.items()
            if monomial[1][-1][-1] == xi
        }
        assert len(part) == 15048
        assert rational_certificate(part) == 28160
        assert sp.expand(exact_coefficient_norm(part) - exact_per_parameter) == 0
    assert sum(bool(real and imaginary) for real, imaginary in action.values()) == 384
    assert sum(bool(real and imaginary) for real, imaginary in increment.values()) == 31008
    return action, increment, exact_per_parameter


def verify_low_momentum_counts():
    for mu in range(4):
        for color in range(3):
            polynomial = current(ORIGIN, mu, color)
            assert len(polynomial) == 4
            assert sum(rational_absolute_bound(c) for c in polynomial.values()) == 4
            for xi in range(4):
                # Count the two forward differences in each F_mu_nu
                # before expanding a difference into its two endpoints.
                derivative_weight = sum(
                    rational_absolute_bound(coefficient)
                    * 2
                    * sum(rational_absolute_bound(matrix[field[-1]][xi])
                          for matrix in BIVECTOR.values())
                    for (_, fields), coefficient in polynomial.items()
                    for field in fields
                )
                assert derivative_weight == 24
    assert Fraction(5, 12) * 18 * 16**2 == 1920
    assert Fraction(5, 6) * 18 * 16 * 96 == 23040


def verify_nonabelian_gauge_completion():
    generators = tuple(-sp.I * msigma(j) / 2 for j in (1, 2, 3))

    def group(scalar, vector, axis):
        return scalar * sp.eye(2) + vector * generators[axis]

    g0 = group(sp.Rational(3, 5), sp.Rational(8, 5), 0)
    gm = group(sp.Rational(5, 13), sp.Rational(24, 13), 1)
    gn = group(sp.Rational(8, 17), sp.Rational(30, 17), 2)
    um = group(sp.Rational(7, 25), sp.Rational(48, 25), 2)
    un = group(sp.Rational(20, 29), sp.Rational(42, 29), 0)
    for matrix in (g0, gm, gn, um, un):
        assert (matrix.H * matrix).applyfunc(sp.expand) == sp.eye(2)
        assert sp.expand(sp.det(matrix)) == 1
    assert g0 * gm != gm * g0

    coefficients = sp.symbols("j0:12")
    currents = [
        sum((coefficients[3 * block + color] * generators[color]
             for color in range(3)), sp.zeros(2))
        for block in range(4)
    ]
    jnu_x, jnu_m, jmu_x, jmu_n = currents
    curl = um * jnu_m * um.H - jnu_x - un * jmu_n * un.H + jmu_x
    transformed_um = g0.H * um * gm
    transformed_un = g0.H * un * gn
    transformed = (
        transformed_um * (gm.H * jnu_m * gm) * transformed_um.H
        - g0.H * jnu_x * g0
        - transformed_un * (gn.H * jmu_n * gn) * transformed_un.H
        + g0.H * jmu_x * g0
    )
    assert (transformed - g0.H * curl * g0).applyfunc(sp.expand) == sp.zeros(2)
    assert sp.expand(sp.trace(transformed * transformed) - sp.trace(curl * curl)) == 0

    # Deleting transports is a genuinely different, noncovariant object.
    untransported = jnu_m - jnu_x - jmu_n + jmu_x
    transformed_bad = (
        gm.H * jnu_m * gm - g0.H * jnu_x * g0
        - gn.H * jmu_n * gn + g0.H * jmu_x * g0
    )
    assert (
        transformed_bad - g0.H * untransported * g0
    ).applyfunc(sp.expand) != sp.zeros(2)


def verify_four_gluino_polarization(action):
    # The very same four spin/color assignments as quartic_gluino_matching.
    assignment = {(0, 0): 0, (1, 3): 1, (0, 2): 2, (1, 1): 3}
    first_components = (1, 1, -1, -1)
    imaginary_second_components = (1, -1, -1, 1)
    fourier = {}
    for (_, fermions), coefficient in action.items():
        modes = [assignment.get((field[2], field[3])) for field in fermions]
        if None in modes or len(set(modes)) != 4:
            continue
        sign = (-1) ** sum(modes[i] > modes[j] for i in range(4)
                          for j in range(i + 1, 4))
        exponent = (
            sum(first_components[mode] * field[1][0]
                for mode, field in zip(modes, fermions)),
            sum(imaginary_second_components[mode] * field[1][1]
                for mode, field in zip(modes, fermions)),
        )
        add_term(fourier, exponent, scale_coefficient(coefficient, sign))
    assert fourier == {(0, 0): (-8, 0), (2, 0): (4, 0), (-2, 0): (4, 0)}

    tau = sp.symbols("tau")
    momenta = (
        tau * sp.Matrix([1, sp.I, 0, 0]),
        tau * sp.Matrix([1, -sp.I, 0, 0]),
        -tau * sp.Matrix([1, sp.I, 0, 0]),
        -tau * sp.Matrix([1, -sp.I, 0, 0]),
    )
    spinors = tuple(sp.eye(4)[:, index] for index in (0, 3, 2, 1))
    for momentum, spinor in zip(momenta, spinors):
        assert momentum.dot(momentum) == 0
        slash = sum((momentum[mu] * GAMMA[mu] for mu in range(4)), sp.zeros(4))
        assert slash * spinor == sp.zeros(4, 1)
    external_factor = 4 * sp.sin(tau / 2) * sp.sinh(tau / 2) / tau**2
    coefficient = sp.Rational(20, 3) * sp.sin(tau)**2 * external_factor**4
    assert sp.limit(external_factor, tau, 0) == 1
    assert sp.limit(coefficient / tau**2, tau, 0) == sp.Rational(20, 3)
    assert sp.limit(sp.diff(coefficient, tau, 2), tau, 0) == sp.Rational(40, 3)
    # Dropping the original Pi factors does change the full coefficient.
    omitted = sp.Rational(20, 3) * sp.sin(tau)**2
    assert sp.series(coefficient - omitted, tau, 0, 7).removeO().coeff(
        tau, 6
    ) == -sp.Rational(1, 54)


def export_coefficients(prefix, action, increment):
    prefix = Path(prefix)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    for suffix, polynomial, description in (
        ("contact", action, "quartic contact density"),
        ("ward_increment", increment, "contact-only A chi^3 xi variation"),
    ):
        path = prefix.with_name(prefix.name + "." + suffix + ".json")
        payload = {
            "description": description,
            "common_factor": {"numerator": SCALE.numerator, "denominator": SCALE.denominator},
            "stripped_existing_color_metric": "<T0,T0>",
            "boson_slot": ["site[4]", "direction", "color"],
            "odd_slot": ["kind: 0=chi, 1=xi", "site[4]", "color", "spin"],
            "density": "sum over all common lattice translations",
            "coefficients": [
                {"bosons": bosons, "odd": fermions,
                 "real": coefficient[0], "imaginary": coefficient[1]}
                for (bosons, fermions), coefficient in sorted(polynomial.items())
            ],
        }
        path.write_text(json.dumps(payload, separators=(",", ":")) + "\n")
        print(f"Exported {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-prefix")
    args = parser.parse_args()
    verify_nonabelian_gauge_completion()
    verify_low_momentum_counts()
    action, increment, exact_per_parameter = construct_contact_and_increment()
    verify_four_gluino_polarization(action)
    print("PASS: exact Wilson-transport covariance; omitted-transport control fails.")
    print("Quartic contact: 822 monomials, diameter 2.")
    print("Ordinary coefficient norm: 700 + 320*sqrt(2); rational certificate: 1340.")
    print("Contact Ward increment: 60192 monomials, diameter 3.")
    print("Each xi component: 15048 monomials; rational certificate: 28160.")
    print(f"Exact ordinary increment norm per xi: {exact_per_parameter}")
    print("Low-momentum certificates: action 1920*rho^2; increment 23040*rho^3.")
    print("Original Pi-normalized four-gluino second derivative: +40/3, common color factor stripped.")
    print("Scope: contact-only increment under the finite plaquette charge, not the full original Ward tensor.")
    if args.json_prefix:
        export_coefficients(args.json_prefix, action, increment)


if __name__ == "__main__":
    main()
