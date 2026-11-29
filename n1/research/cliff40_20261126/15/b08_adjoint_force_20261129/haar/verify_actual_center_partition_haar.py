#!/usr/bin/env python3
"""Exact finite diagnostics for the adjoint conditional-center Haar identity.

This circle/four-state/four-generator fixture tests quotient derivatives,
ordered Berezin contacts and compact integration by parts. It is not a
Wilson-lattice integration, a truncation of its density, or a physical
current-relative estimate. All displayed integrals are exact Laurent
coefficients over Q(i,m); no numerical quadrature is used.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

import sympy as sp


z = sp.Symbol("z", nonzero=True)
m = sp.Symbol("m", real=True)
cosine = (z + z ** -1) / 2
sine = (z - z ** -1) / (2 * sp.I)
cosine_double = (z**2 + z ** -2) / 2
partition = 3 + cosine
states = tuple(itertools.product((-1, 1), repeat=2))
weights = {
    state: sp.expand(
        partition
        * (
            1
            + sp.Rational(1, 4) * state[0] * cosine
            + sp.Rational(1, 5) * state[1] * sine
            + sp.Rational(1, 6) * state[0] * state[1] * cosine_double
        )
    )
    for state in states
}


def derivative(expression):
    """The unrescaled d/dtheta for z=exp(i theta)."""
    return sp.cancel(sp.I * z * sp.diff(expression, z))


def require_zero(expression, label):
    residual = sp.cancel(expression)
    if residual != 0:
        raise AssertionError(f"{label}: {residual}")


def mean(values, state_weights=None):
    if state_weights is None:
        state_weights = weights
    return sp.cancel(
        sum(state_weights[state] * values[state] for state in states)
        / sum(state_weights.values())
    )


def covariance(first, second):
    return sp.cancel(
        mean({state: first[state] * second[state] for state in states})
        - mean(first) * mean(second)
    )


def circle_integral(expression):
    """Normalized compact Haar integral of a Laurent polynomial."""
    expression = sp.cancel(expression)
    numerator, denominator = sp.fraction(expression)
    denominator_terms = sp.Poly(denominator, z).terms()
    if len(denominator_terms) != 1:
        raise AssertionError("A non-Laurent integrand reached the Haar fixture")
    return sp.factor(sp.expand(numerator / denominator).coeff(z, 0))


def grass_clean(polynomial):
    result = {}
    for monomial, coefficient in polynomial.items():
        coefficient = sp.cancel(coefficient)
        if coefficient != 0:
            result[monomial] = coefficient
    return result


def grass_add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for monomial, coefficient in polynomial.items():
            result[monomial] = result.get(monomial, 0) + coefficient
    return grass_clean(result)


def grass_scale(polynomial, scalar):
    return grass_clean(
        {monomial: scalar * coefficient for monomial, coefficient in polynomial.items()}
    )


def grass_product(first, second):
    result = {}
    for left, first_coefficient in first.items():
        for right, second_coefficient in second.items():
            if set(left).intersection(right):
                continue
            inversions = sum(left_index > right_index for left_index in left for right_index in right)
            monomial = tuple(sorted(left + right))
            result[monomial] = result.get(monomial, 0) + (
                (-1) ** inversions * first_coefficient * second_coefficient
            )
    return grass_clean(result)


def grass_derivative(polynomial):
    return grass_clean({monomial: derivative(coefficient) for monomial, coefficient in polynomial.items()})


def require_grass_zero(polynomial, label):
    residual = grass_clean(polynomial)
    if residual:
        raise AssertionError(f"{label}: {residual}")


def berezin(polynomial):
    # Oriented integral reads lambda_1 lambda_2 lambda_3 lambda_4.
    return sp.cancel(polynomial.get((0, 1, 2, 3), 0))


source = {
    state: (2 + sine) * state[0] + cosine * state[0] * state[1]
    for state in states
}
opposite_source = {state: sp.Integer(state[1]) for state in states}
source_derivative = {state: derivative(source[state]) for state in states}
source_second_derivative = {state: derivative(source_derivative[state]) for state in states}
gauge_force = {state: sp.cancel(-derivative(weights[state]) / weights[state]) for state in states}
fermion_action = {(0, 1): m + 1, (2, 3): m + 2 * cosine + 3 * sine}
fermion_force = grass_derivative(fermion_action)
fermion_density = grass_add(
    {(): sp.Integer(1)},
    grass_scale(fermion_action, -1),
    grass_scale(grass_product(fermion_action, fermion_action), sp.Rational(1, 2)),
)


def check_partition_and_quotient():
    require_zero(sum(weights.values()) / 4 - partition, "normalized cover partition")
    require_zero(
        derivative(partition) / partition + mean(gauge_force),
        "derivative of actual partition",
    )
    require_zero(mean(opposite_source) - sine / 5, "remote conditional source")
    require_zero(derivative(mean(opposite_source)) - cosine / 5, "remote response")
    require_zero(
        derivative(mean(opposite_source)) + covariance(opposite_source, gauge_force),
        "zero bare derivative still has conditional-force covariance",
    )
    tested_sources = (source, opposite_source, source_derivative)
    for index, values in enumerate(tested_sources):
        require_zero(
            derivative(mean(values))
            - mean({state: derivative(values[state]) for state in states})
            + covariance(values, gauge_force),
            f"full quotient rule {index}",
        )
    for lift in states:
        relabel = {state: (state[0] * lift[0], state[1] * lift[1]) for state in states}
        changed_weights = {state: weights[relabel[state]] for state in states}
        require_zero(sum(changed_weights.values()) / 4 - partition, "cover lift partition")
        for index, values in enumerate(tested_sources):
            changed_source = {state: values[relabel[state]] for state in states}
            require_zero(
                mean(changed_source, changed_weights) - mean(values),
                f"lift-equivariant quotient {lift}, {index}",
            )
            require_zero(
                derivative(mean(changed_source, changed_weights)) - derivative(mean(values)),
                f"lift-equivariant derivative {lift}, {index}",
            )
    positivity_margin = 1 - sp.Rational(1, 4) - sp.Rational(1, 5) - sp.Rational(1, 6)
    assert positivity_margin == sp.Rational(23, 60)
    assert derivative(partition) != 0
    return {
        "name": "actual_normalized_partition_and_source_quotient",
        "passed": True,
        "partition": "3 + cos(theta)",
        "four_state_weight": "(3+cos(theta))*(1+xi_1*cos(theta)/4+xi_2*sin(theta)/5+xi_1*xi_2*cos(2*theta)/6)",
        "weight_bracket_lower_bound": str(positivity_margin),
        "partition_lower_bound": "2",
        "source_coefficient": "(2+sin(theta))*xi_1+cos(theta)*xi_1*xi_2",
        "opposite_bare_source": "xi_2",
        "opposite_conditional_mean": "sin(theta)/5",
        "opposite_conditional_derivative": "cos(theta)/5",
        "lift_permutations_checked": len(states),
        "quotient_source_tests": len(tested_sources),
    }


def check_complete_berezin_density():
    require_grass_zero(
        grass_add(grass_derivative(fermion_density), grass_product(fermion_density, fermion_force)),
        "unintegrated full density derivative",
    )
    require_zero(
        berezin(fermion_density) - (m + 1) * (m + 2 * cosine + 3 * sine),
        "vacuum Pfaffian",
    )
    basis = tuple(
        subset
        for degree in range(5)
        for subset in itertools.combinations(range(4), degree)
    )
    for index, monomial in enumerate(basis):
        test_source = {monomial: 1 + (index + 1) * cosine + (index + 2) * sine}
        differentiated_insertion = grass_add(
            grass_derivative(test_source),
            grass_scale(grass_product(test_source, fermion_force), -1),
        )
        require_grass_zero(
            grass_add(
                grass_derivative(grass_product(fermion_density, test_source)),
                grass_scale(grass_product(fermion_density, differentiated_insertion), -1),
            ),
            f"full Grassmann density/source derivative {monomial}",
        )
        require_zero(
            derivative(berezin(grass_product(fermion_density, test_source)))
            - berezin(grass_product(fermion_density, differentiated_insertion)),
            f"integrated cofactor derivative {monomial}",
        )
    kernel_checks = []
    for first, second in ((0, 1), (1, 0)):
        ordered_pair = grass_product({(first,): 1}, {(second,): 1})
        ordered_sign = 1 if first == 0 else -1
        source_cofactor = berezin(grass_product(fermion_density, ordered_pair))
        contact = berezin(grass_product(fermion_density, grass_product(ordered_pair, fermion_force)))
        require_zero(source_cofactor + ordered_sign * (m + 2 * cosine + 3 * sine), "ordered source cofactor")
        require_zero(derivative(source_cofactor) + contact, "ordered cofactor density contact")
        at_kernel = {z: 1, m: -2}
        require_zero(berezin(fermion_density).subs(at_kernel), "vacuum kernel")
        require_zero(source_cofactor.subs(at_kernel), "source cofactor kernel")
        require_zero(contact.subs(at_kernel) - ordered_sign * 3, "nonzero contact at kernel")
        kernel_checks.append(
            {
                "source_order": [first + 1, second + 1],
                "theta": "0",
                "mass": "-2",
                "vacuum_Pfaffian": "0",
                "source_cofactor": "0",
                "four_gluino_contact": str(ordered_sign * 3),
            }
        )
    return {
        "name": "complete_inverse_free_Berezin_density_and_both_source_orders",
        "passed": True,
        "action": "(m+1)*lambda_1*lambda_2+(m+2*cos(theta)+3*sin(theta))*lambda_3*lambda_4",
        "oriented_top_monomial": "lambda_1*lambda_2*lambda_3*lambda_4",
        "all_Grassmann_basis_monomials_checked": len(basis),
        "gauge_dependent_coefficients_checked": True,
        "kernel_checks": kernel_checks,
        "inverse_Pfaffian_used": False,
    }


def check_integrated_ordered_force():
    rows = []
    for differentiated_slot in (1, 2):
        for first, second in ((0, 1), (1, 0)):
            ordered_sign = 1 if first == 0 else -1
            ordered_pair = grass_product({(first,): 1}, {(second,): 1})
            if differentiated_slot == 1:
                derivative_product = mean(source_derivative) * mean(opposite_source)
                gauge_coefficient = mean({state: source_derivative[state] * gauge_force[state] for state in states}) * mean(opposite_source)
                laplacian_coefficient = mean(source_second_derivative) * mean(opposite_source)
                remote_coefficient = mean(source_derivative) * derivative(mean(opposite_source))
            else:
                derivative_product = mean(opposite_source) * mean(source_derivative)
                gauge_coefficient = mean(opposite_source) * mean({state: source_derivative[state] * gauge_force[state] for state in states})
                laplacian_coefficient = mean(opposite_source) * mean(source_second_derivative)
                remote_coefficient = derivative(mean(opposite_source)) * mean(source_derivative)

            full_force_insertion = grass_add(
                grass_scale(ordered_pair, gauge_coefficient),
                grass_product(grass_scale(ordered_pair, derivative_product), fermion_force),
            )
            full_force_integrand = sp.cancel(partition * berezin(grass_product(fermion_density, full_force_insertion)))
            laplacian_integrand = sp.cancel(partition * berezin(grass_product(fermion_density, grass_scale(ordered_pair, laplacian_coefficient))))
            remote_integrand = sp.cancel(partition * berezin(grass_product(fermion_density, grass_scale(ordered_pair, remote_coefficient))))
            derivative_test = sp.cancel(partition * berezin(grass_product(fermion_density, grass_scale(ordered_pair, derivative_product))))
            require_zero(
                full_force_integrand - laplacian_integrand - remote_integrand + derivative(derivative_test),
                f"unintegrated complete ordered Haar identity {differentiated_slot}, {first}, {second}",
            )
            require_zero(circle_integral(derivative(derivative_test)), "compact Haar total derivative")
            full_force = circle_integral(full_force_integrand)
            laplacian = circle_integral(laplacian_integrand)
            remote = circle_integral(remote_integrand)
            require_zero(full_force - laplacian - remote, "integrated full force identity")
            require_zero(full_force + ordered_sign * (m + 6) / 80, "exact integrated force")
            require_zero(laplacian - ordered_sign * (m + 6) / 160, "exact bare Laplacian")
            require_zero(remote + ordered_sign * 3 * (m + 6) / 160, "exact remote response")

            cofactor = berezin(grass_product(fermion_density, ordered_pair))
            density_contact = berezin(grass_product(fermion_density, grass_product(ordered_pair, fermion_force)))
            partition_term = circle_integral(derivative(partition) * cofactor * derivative_product)
            contact_term = circle_integral(partition * density_contact * derivative_product)
            require_zero(partition_term - ordered_sign * (m + 4) / 160, "actual partition derivative term")
            require_zero(contact_term + ordered_sign * sp.Rational(3, 80), "actual four-gluino term")
            full_haar_expansion = (
                partition * cofactor * derivative(derivative_product)
                + derivative(partition) * cofactor * derivative_product
                + partition * derivative(cofactor) * derivative_product
            )
            require_zero(full_haar_expansion - derivative(derivative_test), "full density product rule")
            require_zero(circle_integral(full_haar_expansion), "full expanded Haar identity")
            missing_partition_residual = circle_integral(full_haar_expansion - derivative(partition) * cofactor * derivative_product)
            missing_density_residual = circle_integral(full_haar_expansion - partition * derivative(cofactor) * derivative_product)
            require_zero(missing_partition_residual + partition_term, "partition omission residual sign")
            require_zero(missing_density_residual - contact_term, "density omission residual sign")

            at_mass = lambda value: str(sp.factor(value.subs(m, sp.Rational(1, 7))))
            assert full_force.subs(m, sp.Rational(1, 7)) != laplacian.subs(m, sp.Rational(1, 7))
            assert partition_term.subs(m, sp.Rational(1, 7)) != 0
            assert contact_term != 0
            rows.append(
                {
                    "differentiated_slot": differentiated_slot,
                    "source_order": [first + 1, second + 1],
                    "mass": "1/7",
                    "full_gauge_plus_density_force": at_mass(full_force),
                    "conditional_bare_Laplacian": at_mass(laplacian),
                    "opposite_conditional_derivative": at_mass(remote),
                    "partition_derivative_term": at_mass(partition_term),
                    "four_gluino_density_contact": at_mass(contact_term),
                    "Haar_residual_if_partition_derivative_omitted": at_mass(missing_partition_residual),
                    "Haar_residual_if_density_derivative_omitted": at_mass(missing_density_residual),
                    "force_residual_if_opposite_mean_derivative_omitted": at_mass(remote),
                }
            )
    return {
        "name": "integrated_ordered_force_identity_with_all_three_contacts",
        "passed": True,
        "exact_Haar_rule": "constant Laurent coefficient for z=exp(i*theta)",
        "numeric_quadrature_used": False,
        "both_differentiated_slots_and_both_odd_orders": rows,
    }


def verify():
    groups = [
        check_partition_and_quotient(),
        check_complete_berezin_density(),
        check_integrated_ordered_force(),
    ]
    return {
        "schema": "b08-actual-center-partition-haar-v1",
        "input_commit": "9125bd8d4251e5a165d96a016ab3781f23ea25cd",
        "scientific_check_groups": len(groups),
        "all_passed": all(group["passed"] for group in groups),
        "scope": "Exact compact-circle, four-center-state and complete four-generator Berezin diagnostic. No physical Wilson-current estimate or asymptotic conclusion.",
        "groups": groups,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the deterministic exact receipt")
    parser.add_argument("--check", type=Path, help="Compare a receipt without writing files")
    args = parser.parse_args()
    if args.output and args.check:
        parser.error("choose only one of --output and --check")
    receipt = verify()
    if args.output:
        args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if args.check:
        expected = json.loads(args.check.read_text(encoding="utf-8"))
        if expected != receipt:
            raise AssertionError("Exact receipt does not match the recomputed diagnostic")
    print(json.dumps({"all_passed": receipt["all_passed"], "scientific_check_groups": receipt["scientific_check_groups"], "read_only_receipt_check": bool(args.check)}))


if __name__ == "__main__":
    main()
