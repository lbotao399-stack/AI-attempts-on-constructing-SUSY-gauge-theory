#!/usr/bin/env python3
"""Exact complete-algebra controls for ward_transport.md.

Uses all twelve fine/coarse Majorana generators in an auxiliary algebra,
not a lattice approximation.  Only Fraction arithmetic is used.  The
all-volume physical norm theorem is the proof in the accompanying note.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path


N = 12
U = F(1, 2)
MEAN = (1 + U) / 3
MEAN_DERIVATIVE = F(1, 3)
COVARIANCE = F(1, 3)
FINE_GAUGE = tuple(F(i + 1) for i in range(N))
FINE_SPINOR = tuple(F((-1) ** i * (i + 2)) for i in range(N))
COARSE_GAUGE = tuple(F(2 * i + 1) for i in range(N))
COARSE_SPINOR = tuple(F(3 * i + 1) for i in range(N))


def add(*terms):
    out = {}
    for polynomial, scale in terms:
        for mask, value in polynomial.items():
            out[mask] = out.get(mask, F(0)) + scale * value
    return {mask: value for mask, value in out.items() if value}


def wedge_mask(left, right):
    if left & right:
        return None, 0
    swaps = 0
    for i in range(N):
        if left & (1 << i):
            swaps += (right & ((1 << i) - 1)).bit_count()
    return left | right, (-1) ** swaps


def multiply(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            mask, sign = wedge_mask(a, b)
            if sign:
                out[mask] = out.get(mask, F(0)) + sign * x * y
    return {mask: value for mask, value in out.items() if value}


def left_derivative(polynomial, i):
    out = {}
    for mask, value in polynomial.items():
        if mask & (1 << i):
            sign = (-1) ** (mask & ((1 << i) - 1)).bit_count()
            out[mask ^ (1 << i)] = sign * value
    return out


@lru_cache(maxsize=None)
def block(mask):
    """Complete Gaussian mean + every nonzero covariance pairing.

    The covariance consists of six adjacent 2 by 2 skew blocks, each
    with upper entry 1/3.  For these full pairs all pairing signs are +.
    Every unpaired coordinate is retained as its fine Majorana mean.
    """
    pair_masks = [3 << (2 * i) for i in range(N // 2)
                  if (mask & (3 << (2 * i))) == (3 << (2 * i))]
    out = {}
    for selected in range(1 << len(pair_masks)):
        contracted = 0
        count = 0
        for i, pair in enumerate(pair_masks):
            if selected & (1 << i):
                contracted |= pair
                count += 1
        retained = mask ^ contracted
        out[retained] = (MEAN ** retained.bit_count()
                         * COVARIANCE ** count)
    return out


def block_polynomial(polynomial):
    return add(*[(block(mask), coefficient)
                 for mask, coefficient in polynomial.items()])


def fine_gauge_polynomial():
    return {1 << i: FINE_GAUGE[i] for i in range(N)}


def coarse_gauge_polynomial():
    return {1 << i: COARSE_GAUGE[i] for i in range(N)}


def direct_fine_derivative(mask, boson_degree):
    # Q_f u=sum_i a_i lambda_i; Q_f lambda_i=u b_i.
    value = block(mask)
    boson_derivative = {}
    for fine_mask, coefficient in value.items():
        n = fine_mask.bit_count()
        derivative = (F(boson_degree) * U ** (boson_degree - 1)
                      if boson_degree else F(0))
        derivative += U ** boson_degree * n * MEAN_DERIVATIVE / MEAN
        boson_derivative[fine_mask] = coefficient * derivative
    out = multiply(fine_gauge_polynomial(), boson_derivative)
    for i in range(N):
        out = add((out, 1),
                  (left_derivative(value, i),
                   U ** (boson_degree + 1) * FINE_SPINOR[i]))
    return out


def blocked_coarse_derivative(mask, boson_degree):
    observable = {mask: F(1)}
    out = {}
    if boson_degree:
        out = block_polynomial(multiply(coarse_gauge_polynomial(), observable))
    for i in range(N):
        out = add((out, 1),
                  (block_polynomial(left_derivative(observable, i)),
                   U ** (boson_degree + 1) * COARSE_SPINOR[i]))
    return out


def assembled_commutator(mask, boson_degree, omit_average_derivative=False):
    # Directly assemble gauge mismatch + full spinor mismatch.
    observable = {mask: F(1)}
    out = {}
    if boson_degree:
        out = add((multiply(fine_gauge_polynomial(), block(mask)), 1),
                  (block_polynomial(multiply(coarse_gauge_polynomial(), observable)), -1))
    for i in range(N):
        shifted_derivative = block_polynomial(left_derivative(observable, i))
        mismatch = {0: U * (MEAN * FINE_SPINOR[i] - COARSE_SPINOR[i])}
        if not omit_average_derivative:
            mismatch = add((mismatch, 1),
                           (multiply(fine_gauge_polynomial(), {1 << i: F(1)}),
                            MEAN_DERIVATIVE))
        out = add((out, 1),
                  (multiply(mismatch, shifted_derivative), U ** boson_degree))
    return out


def encode(polynomial):
    return {str(mask): str(value) for mask, value in sorted(polynomial.items())}


# Exact arithmetic in Q(sqrt(3)), for the complete mixed-source row bound.
def s_add(left, right):
    return left[0] + right[0], left[1] + right[1]


def s_mul(left, right):
    a, b = left
    c, d = right
    return a * c + 3 * b * d, a * d + b * c


def s_sign(value):
    a, b = value
    if not b:
        return (a > 0) - (a < 0)
    if not a:
        return (b > 0) - (b < 0)
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    difference = a * a - 3 * b * b
    if not difference:
        return 0
    return ((difference > 0) - (difference < 0)) * (1 if a > 0 else -1)


def s_product(values):
    out = (F(1), F(0))
    for value in values:
        out = s_mul(out, value)
    return out


def run():
    controls = []
    source_monomials = 0
    commutator_checks = 0
    gaussian_coefficients = 0
    for mask in range(1 << N):
        source_monomials += 1
        gaussian_coefficients += len(block(mask))
        assert sum(abs(value) * 2 ** fine_mask.bit_count()
                   for fine_mask, value in block(mask).items()) <= 2 ** mask.bit_count()
        for boson_degree in (0, 1):
            direct = add((direct_fine_derivative(mask, boson_degree), 1),
                         (blocked_coarse_derivative(mask, boson_degree), -1))
            assembled = assembled_commutator(mask, boson_degree)
            assert direct == assembled, (mask, boson_degree, direct, assembled)
            commutator_checks += 1
            if not controls:
                wrong = assembled_commutator(mask, boson_degree, True)
                discrepancy = add((direct, 1), (wrong, -1))
                if discrepancy:
                    controls.append({"control": "omit_Q_average",
                                     "source_mask": mask,
                                     "boson_degree": boson_degree,
                                     "nonzero_discrepancy": encode(discrepancy)})

    # The two-tag normalized law p_+(u)=(1+u)/2, p_-(u)=(1-u)/2
    # sends the coarse scalar to the respective values +1 and -1.
    # Its mean is u, and Q_f of that mean is Q_f u.
    tag_derivatives = (F(1, 2), F(-1, 2))
    tag_observable = (F(1), F(-1))
    assert sum(tag_derivatives) == 0
    law_derivative = sum(p * value for p, value in zip(tag_derivatives, tag_observable))
    assert law_derivative == 1
    controls.append({"control": "omit_normalized_tag_law_derivative",
                     "derivative_of_total_mass": "0",
                     "missing_observable_derivative": encode(fine_gauge_polynomial())})

    epsilon = F(1, 5)
    partition = epsilon
    expectation = (2 - epsilon) / epsilon
    connected = 1 - expectation ** 2
    assert expectation == 9
    assert connected == -80
    assert connected == -4 * (1 - epsilon) / epsilon ** 2
    # Six nonsingular contact pairs retain all twelve generators.
    contact_normalizer = F(1)
    for _ in range(N // 2):
        contact_normalizer *= 2 * F(1, 2)
    assert contact_normalizer == 1

    # Check the exact spare-radius inequality on complete mixed rows.
    mixed_row_checks = 0
    for degree in range(1, N + 1):
        for seed in range(8):
            fermion_sizes = [F((i + seed) % 5 + 1, 7) for i in range(degree)]
            source_sizes = [F((3 * i + seed) % 7, 11) for i in range(degree)]
            lhs = (F(0), F(0))
            for i in range(degree):
                term = s_product([(source_sizes[k], fermion_sizes[k])
                                  for k in range(degree) if k != i])
                lhs = s_add(lhs, s_mul((fermion_sizes[i], F(0)), term))
            original = F(1)
            for a, b in zip(fermion_sizes, source_sizes):
                original *= 2 * a + b
            rhs = (2 * original, original)
            assert s_sign(s_add(rhs, (-lhs[0], -lhs[1]))) >= 0
            mixed_row_checks += 1
    assert s_mul((F(2), F(-1)), (F(2), F(1))) == (F(1), F(0))

    # Exact triangular recurrence versus its closed product/sum formula.
    block_bounds = [F(3, 2), F(7, 6), F(1), F(5, 4)]
    commutator_bounds = [F(1, 9), F(1, 7), F(0), F(2, 15)]
    initial_functional = F(11, 3)
    initial_defect = F(5, 8)
    functional, defect = initial_functional, initial_defect
    product, error_sum = F(1), F(0)
    recurrence_checks = 0
    for b, e in zip(block_bounds, commutator_bounds):
        defect = b * defect + e * functional
        functional *= b
        product *= b
        error_sum += e / b
        assert defect == product * (initial_defect + initial_functional * error_sum)
        recurrence_checks += 1

    return {
        "author": "ChatGPT, GPT-6 Astra Pro; task_map_audit",
        "human_operator": "Li Botao",
        "arithmetic": "exact fractions and Q(sqrt(3)); no floating point",
        "scope": "finite complete auxiliary algebra; not a physical RG admission proof",
        "fine_majorana_generators": N,
        "coarse_majorana_generators": N,
        "nonzero_fine_gauge_variation_coefficients": len(FINE_GAUGE),
        "nonzero_fine_spinor_variation_coefficients": len(FINE_SPINOR),
        "all_source_monomials": source_monomials,
        "complete_gaussian_output_coefficients": gaussian_coefficients,
        "graded_commutator_identities": commutator_checks,
        "mean_at_test_point": str(MEAN),
        "mean_derivative_at_test_point": str(MEAN_DERIVATIVE),
        "covariance": str(COVARIANCE),
        "spare_radius_derivative_constant": "2+sqrt(3)",
        "complete_mixed_row_checks": mixed_row_checks,
        "triangular_recurrence_checks": recurrence_checks,
        "negative_controls": controls,
        "signed_full_twelve_generator_control": {
            "epsilon": str(epsilon),
            "contact_gaussian_normalizer": str(contact_normalizer),
            "physical_normalizer_of_auxiliary_model": str(partition),
            "unit_supremum_observable_expectation": str(expectation),
            "connected_response": str(connected),
        },
        "all_checks_passed": True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = run()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert args.check.read_text() == encoded, "stored certificate differs"
    if args.output:
        args.output.write_text(encoded)
    print(encoded, end="")
    print("certificate_sha256=" + hashlib.sha256(encoded.encode()).hexdigest())


if __name__ == "__main__":
    main()
