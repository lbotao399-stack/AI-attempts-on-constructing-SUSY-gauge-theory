#!/usr/bin/env python3
"""Exact source/contact algebra and stationary-current arithmetic.

The exterior-product convention follows the accepted complete source
dictionary replay. The finite calculations here do not establish a
multiscale norm or a Ward cancellation.
"""
import json
from pathlib import Path
import sympy as sp


def add(*terms):
    out = {}
    for term in terms:
        for mask, coefficient in term.items():
            out[mask] = out.get(mask, 0) + coefficient
    return {mask: sp.expand(value) for mask, value in out.items()
            if sp.expand(value) != 0}


def scale(term, coefficient):
    return {mask: sp.expand(value * coefficient)
            for mask, value in term.items()
            if sp.expand(value * coefficient) != 0}


def multiply(left, right):
    out = {}
    for x, a in left.items():
        for y, b in right.items():
            if x & y:
                continue
            parity = sum(
                (y & ((1 << i) - 1)).bit_count()
                for i in range(x.bit_length()) if x & (1 << i)
            )
            mask = x | y
            out[mask] = out.get(mask, 0) + (-1) ** parity * a * b
    return {mask: sp.expand(value) for mask, value in out.items()
            if sp.expand(value) != 0}


def exponential(term, generators):
    out = {0: sp.Integer(1)}
    power = {0: sp.Integer(1)}
    for n in range(1, generators + 1):
        power = scale(multiply(power, term), sp.Rational(1, n))
        out = add(out, power)
        if not power:
            return out
    assert not multiply(power, term)
    return out


def same(left, right):
    for mask in set(left) | set(right):
        assert sp.cancel(left.get(mask, 0) - right.get(mask, 0)) == 0


def source_translation():
    precision, stationary_source = sp.symbols(
        "precision stationary_source", nonzero=True
    )
    generators = [{1 << i: sp.Integer(1)} for i in range(8)]
    lam0, lam1, chi0, chi1, eta0, eta1, zeta0, zeta1 = generators
    translated0 = add(eta0, scale(zeta0, stationary_source))
    translated1 = add(eta1, scale(zeta1, stationary_source))
    action = add(
        scale(multiply(lam0, lam1), -precision),
        scale(add(multiply(chi0, lam1),
                  scale(multiply(chi1, lam0), -1)), sp.sqrt(3)),
        scale(multiply(chi0, chi1), -3),
        multiply(translated0, lam0),
        multiply(translated1, lam1),
    )

    def integrate_fine(polynomial):
        # Oriented charge-pair convention: integral exp(-k lambda0 lambda1)=k.
        return {mask >> 2: -value
                for mask, value in polynomial.items() if mask & 3 == 3}

    exact = integrate_fine(exponential(action, 8))
    external = [{1 << i: sp.Integer(1)} for i in range(6)]
    c0, c1, e0, e1, z0, z1 = external
    ep0 = add(e0, scale(z0, stationary_source))
    ep1 = add(e1, scale(z1, stationary_source))
    completed = add(
        scale(multiply(c0, c1), -3 + 3 / precision),
        scale(add(multiply(ep0, c0), multiply(ep1, c1)),
              sp.sqrt(3) / precision),
        scale(multiply(ep0, ep1), 1 / precision),
    )
    expected = scale(exponential(completed, 6), precision)
    same(exact, expected)

    # The full translated shift has both original and current sources.
    mean0 = add(scale(c0, sp.sqrt(3) / precision),
                scale(ep1, 1 / precision))
    mean1 = add(scale(c1, sp.sqrt(3) / precision),
                scale(ep0, -1 / precision))
    fine_exp = exponential(action, 8)
    same(integrate_fine(multiply(lam0, fine_exp)),
         multiply(mean0, expected))
    same(integrate_fine(multiply(lam1, fine_exp)),
         multiply(mean1, expected))
    return {
        "complete_charge_pair_generating_identity": True,
        "both_full_translated_conditional_means": True,
        "retained_source_mixed_contact_and_current_squared_contact": True,
        "nonzero_external_coefficients_checked": len(expected),
        "scope": "Universal full charge-pair algebra; six pairs tensor to all "
                 "twelve Majorana coordinates. No field or source quotient.",
    }


def gaussian_translation():
    phi, covariance = sp.symbols("phi covariance")
    generators = [{1 << i: sp.Integer(1)} for i in range(6)]
    current = add(*(multiply(generators[2 * i], generators[2 * i + 1])
                    for i in range(3)))
    exp_current = exponential(scale(current, phi), 6)

    def average(poly, degree=0):
        answer = {}
        for mask, coefficient in poly.items():
            expression = sp.Poly(coefficient * phi ** degree, phi)
            result = 0
            for (power,), scalar in expression.terms():
                if power % 2 == 0:
                    moment = (sp.Integer(1) if power == 0
                              else sp.factorial2(power - 1))
                    result += scalar * moment * covariance ** (power // 2)
            if result:
                answer[mask] = sp.expand(result)
        return answer

    current2 = multiply(current, current)
    current3 = multiply(current2, current)
    assert current3
    gaussian_factor = exponential(scale(current2, covariance / 2), 6)
    same(average(exp_current), gaussian_factor)
    same(average(exp_current, 1),
         multiply(scale(current, covariance), gaussian_factor))
    same(average(exp_current, 3),
         multiply(add(scale(current, 3 * covariance ** 2),
                      scale(current3, covariance ** 3)), gaussian_factor))
    return {
        "even_nilpotent_gaussian_shift": True,
        "linear_and_cubic_odd_insertions_checked": True,
        "cubic_source_term_nonzero": True,
        "scope": "Exact Gaussian algebra; no assertion that a full physical "
                 "Ward coefficient is nonzero.",
    }


def axial_arithmetic():
    size = 6
    laplacian = sp.zeros(size)
    block = sp.zeros(2, size)
    for x in range(size):
        laplacian[x, x] += 2
        laplacian[x, (x - 1) % size] -= 1
        laplacian[x, (x + 1) % size] -= 1
        block[x // 3, x] = 1
    profile = (27 * laplacian + block.T * block).inv() * (
        block.T * sp.Matrix([1, -1])
    )
    expected = sp.Matrix([3, 5, 3, -3, -5, -3]) / 119
    assert profile == expected
    assert (27 * laplacian + block.T * block) * profile == (
        block.T * sp.Matrix([1, -1])
    )
    fluxes = [profile[(x + 1) % size] - profile[x] for x in range(size)]
    clover = [(profile[(x + 1) % size] - profile[(x - 1) % size]) / 2
              for x in range(size)]
    assert clover == [sp.Rational(v, 119) for v in (4, 0, -4, -4, 0, 4)]
    longitudinal = [
        -sum(profile[3 * x + r] - profile[(3 * x + 3 + r) % size]
             for r in range(3)) / 9
        for x in range(2)
    ]
    assert longitudinal == [-sp.Rational(22, 1071), sp.Rational(22, 1071)]

    retained_volume = 9 * 18 * 9 * 9
    full_nonforest_dimension = 732 * retained_volume
    finite_width_error_constant = (
        4 * 6816 * 7200 * retained_volume * 18 * full_nonforest_dimension
    )
    assert retained_volume == 13122
    assert full_nonforest_dimension == 9605304
    assert finite_width_error_constant == 445354374485046067200

    # Exact normalized-kernel quadratic identity, with its normalization slope.
    amplitude, m1, m2, coupling, log_slope = sp.symbols(
        "amplitude m1 m2 coupling log_slope"
    )
    f = 1 - m2 * amplitude ** 2 / 8
    a = 1 - (m2 - m1 ** 2) * amplitude ** 2 / 8
    potential_to_second_order = 4 * (1 - f) + (
        coupling ** 2 * log_slope * 4 * (a - 1) / coupling ** 2
    )
    coefficient = sp.expand(potential_to_second_order).coeff(amplitude, 2)
    assert sp.expand(coefficient - (
        m1 ** 2 + (1 - log_slope) * (m2 - m1 ** 2)
    ) / 2) == 0
    return {
        "fine_profile": list(map(str, profile)),
        "plaquette_fluxes": list(map(str, fluxes)),
        "complete_clover_linear_coefficients": list(map(str, clover)),
        "longitudinal_correction": list(map(str, longitudinal)),
        "retained_periods": [9, 18, 9, 9],
        "retained_volume": retained_volume,
        "full_nonforest_real_dimension": full_nonforest_dimension,
        "finite_width_curvature_error_constant": finite_width_error_constant,
        "exact_finite_width_quadratic_identity": True,
        "full_space_stationarity_input": (
            "PR 71 ff9f764c10e2c1f52717f777ba68581081936e0e, "
            "full_space_review.md"
        ),
        "scope": "Finite rational checks. Full-space stationarity is the "
                 "separately pinned analytical input, not inferred from "
                 "the six-coordinate solve.",
    }


def full_clifford_current():
    two = sp.eye(2)
    zero = sp.zeros(2)
    pauli = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]
    gamma = [sp.BlockMatrix([[zero, two], [two, zero]]).as_explicit()]
    gamma += [
        sp.BlockMatrix([[zero, -sp.I * matrix],
                        [sp.I * matrix, zero]]).as_explicit()
        for matrix in pauli
    ]
    planes = [(rho, sigma) for rho in range(4) for sigma in range(rho + 1, 4)]
    for mu in range(4):
        current_blocks = [
            gamma[rho] * gamma[sigma] * gamma[mu]
            for rho, sigma in planes
        ]
        for i, first in enumerate(current_blocks):
            for j, second in enumerate(current_blocks):
                assert sp.trace(first.adjoint() * second) == (4 if i == j else 0)
    return {
        "all_six_curvature_planes_retained": True,
        "all_four_current_directions_checked": True,
        "full_spinor_trace_orthogonality": True,
        "trace_pairs_checked": 4 * 6 * 6,
    }


def main():
    result = {
        "input_commit": "8316bf4e302d1e3c734f433907e174c983628666",
        "input_tree": "14cf174860b37f6849d2dcc1cd18ddabf35d5ee9",
        "source_translation": source_translation(),
        "gaussian_translation": gaussian_translation(),
        "stationary_current": axial_arithmetic(),
        "full_clifford_current": full_clifford_current(),
        "scientific_scope": (
            "Exact algebra and finite arithmetic. No C14/C15 completion, "
            "physical Ward cancellation, signed trajectory or score change."
        ),
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    Path(__file__).with_name("curved_source_transport_certificate.json").write_text(
        output, encoding="utf-8"
    )
    print(output, end="")


if __name__ == "__main__":
    main()
