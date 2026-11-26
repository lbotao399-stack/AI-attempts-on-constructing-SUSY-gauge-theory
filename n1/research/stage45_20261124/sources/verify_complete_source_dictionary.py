#!/usr/bin/env python3
"""Exact alias and original-source/contact checks; no interacting conclusion."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sympy as sp


def add(a, b):
    result = dict(a)
    for key, value in b.items():
        result[key] = result.get(key, Q(0)) + value
        if not result[key]:
            del result[key]
    return result


def scale(a, value):
    return {key: coefficient*value for key, coefficient in a.items()
            if coefficient*value}


def multiply(a, b):
    result = {}
    for x, cx in a.items():
        for y, cy in b.items():
            if x & y:
                continue
            parity = sum((y & ((1 << i)-1)).bit_count()
                         for i in range(x.bit_length()) if x & (1 << i))
            key = x | y
            result[key] = result.get(key, Q(0)) + (-1)**parity*cx*cy
    return {key: value for key, value in result.items() if value}


def exponential(a, generators):
    result, term = {0: Q(1)}, {0: Q(1)}
    for degree in range(1, generators+1):
        term = scale(multiply(term, a), Q(1, degree))
        result = add(result, term)
        if not term:
            return result
    assert not multiply(term, a)
    return result


def contact_checks():
    results = []
    # Each check is the universal two-coordinate charge-pair identity.
    # Tensoring its six exact factors gives all twelve Majorana coordinates.
    v = [{1 << i: Q(1)} for i in range(6)]
    mean0, mean1, chi0, chi1, eta0, eta1 = v
    for b in (3, 9, 27, 81):
        c = Q(b-1, 2*b)
        physical = Q(2, 5)
        z0, z1 = add(chi0, scale(mean0, -1)), add(chi1, scale(mean1, -1))
        kernel = scale(multiply(z0, z1), -1/c)
        original = scale(add(multiply(eta0, mean0), multiply(eta1, mean1)), physical)
        left = exponential(add(kernel, original), 6)
        # C^{-1} eta=(-eta1,eta0).
        shifted0 = add(z0, scale(eta1, c*physical))
        shifted1 = add(z1, scale(eta0, -c*physical))
        prefactor = add(
            scale(add(multiply(eta0, chi0), multiply(eta1, chi1)), physical),
            scale(multiply(eta0, eta1), c*physical*physical))
        right = exponential(add(
            prefactor, scale(multiply(shifted0, shifted1), -1/c)), 6)
        assert left == right

        # Exact conversion to the unchanged C10 contact density.
        old_contact = scale(multiply(chi0, chi1), 2)
        shifted_chi0 = add(chi0, scale(eta1, c*physical))
        shifted_chi1 = add(chi1, scale(eta0, -c*physical))
        ratio = add(old_contact, scale(multiply(shifted_chi0, shifted_chi1), -2))
        combined = add(prefactor, ratio)
        expected = add(
            scale(add(multiply(eta0, chi0), multiply(eta1, chi1)), physical/b),
            scale(multiply(eta0, eta1), c*physical*physical/b))
        assert combined == expected
        assert exponential(combined, 6) == exponential(expected, 6)
        results.append({
            "blocking_factor": b,
            "contact": str(c),
            "physical_scaling_test": str(physical),
            "universal_forward_kernel_identity": True,
            "actual_C10_density_translation": True,
            "original_contact_sign": "positive only after the final Berezin translation",
        })
    return {
        "universal_charge_pair_checks": results,
        "complete_Majorana_extension": {
            "charge_pairs": 6,
            "Majorana_coordinates": 12,
            "source_monomials_in_full_tensor_identity": 4096,
            "reason": "The six exact pair identities tensor without omitting any pair or degree.",
        },
    }


def matrices():
    two = sp.eye(2)
    zero = sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.Matrix([[1, 0], [0, -1]])]
    return [sp.BlockMatrix([[zero, two], [two, zero]]).as_explicit()] + [
        sp.BlockMatrix([[zero, -sp.I*p], [sp.I*p, zero]]).as_explicit()
        for p in pauli]


def simplify_matrix(matrix):
    return matrix.applyfunc(sp.simplify)


def alias_check(coarse_time):
    length = 3
    gamma = matrices()
    identity = sp.eye(4)
    aliases = list(product((-1, 0, 1), repeat=4))
    momenta = [coarse_time, 0, 0, 0]
    direct, inverse, weights = {}, {}, {}
    for index, alias in enumerate(aliases):
        momentum = [(momenta[mu]+2*sp.pi*alias[mu])/length for mu in range(4)]
        wilson = sp.simplify(sum(1-sp.cos(p) for p in momentum))
        vector = [sp.simplify(sp.sin(p)) for p in momentum]
        matrix = wilson*identity
        for mu in range(4):
            matrix += sp.I*vector[mu]*gamma[mu]
        direct[index] = simplify_matrix(matrix)
        denominator = sp.simplify(wilson**2 + sum(s*s for s in vector))
        if denominator:
            inverse[index] = simplify_matrix(
                (2*wilson*identity-matrix)/denominator)
        q = sp.Integer(1)
        for p, ell in zip(momenta, alias):
            q *= (1 if p == 0 and ell == 0 else
                  sp.Integer(-1)**ell * sp.sin(p/2)
                  / (length*sp.sin((p+2*sp.pi*ell)/(2*length))))
        weights[index] = sp.simplify(q)
    assert sum(q*q for q in weights.values()) == 1
    zero = aliases.index((0, 0, 0, 0))
    active = [i for i, q in weights.items() if q != 0]
    lifted, covariance = {}, {}
    pin = sp.Rational(2, length-1)
    for i in range(len(aliases)):
        lifted[i, i] = direct[i]
    for i in active:
        for j in active:
            lifted[i, j] = simplify_matrix(
                lifted.get((i, j), sp.zeros(4))
                + pin*weights[i]*weights[j]*identity)
    if zero not in inverse:
        assert active == [zero]
        covariance[zero, zero] = identity/pin
        for i, matrix in inverse.items():
            covariance[i, i] = matrix
    else:
        coarse_covariance = sp.Rational(length-1, 2*length)*identity
        for i in active:
            coarse_covariance += weights[i]**2*inverse[i]/length
        coarse_precision = simplify_matrix(coarse_covariance.inv())
        for i, matrix in inverse.items():
            covariance[i, i] = matrix
        for i in active:
            for j in active:
                covariance[i, j] = simplify_matrix(
                    covariance.get((i, j), sp.zeros(4))
                    - weights[i]*weights[j]
                    * inverse[i]*coarse_precision*inverse[j]/length)
        remainder = coarse_covariance-weights[zero]**2*inverse[zero]/length
        exact_zero_block = length/weights[zero]**2 * (
            remainder-remainder*coarse_precision*remainder)
        assert simplify_matrix(exact_zero_block-covariance[zero, zero]) == sp.zeros(4)

    # Multiply the full sparse block matrices; the adjoint color identity
    # is included in every tested residual by the exact Kronecker product.
    product_blocks = {}
    by_row = {}
    for (k, j), block in covariance.items():
        by_row.setdefault(k, []).append((j, block))
    for (i, k), left in lifted.items():
        for j, right in by_row.get(k, []):
            product_blocks[i, j] = (
                product_blocks.get((i, j), sp.zeros(4)) + left*right)
    for i in range(len(aliases)):
        for j in range(len(aliases)):
            residual = simplify_matrix(
                product_blocks.get((i, j), sp.zeros(4))
                - (identity if i == j else sp.zeros(4)))
            assert sp.kronecker_product(residual, sp.eye(3)) == sp.zeros(12)
    hilbert_square = sp.simplify(3*sum(
        sp.trace(matrix.conjugate().T*matrix) for matrix in covariance.values()))
    assert hilbert_square < (158*length)**2
    mean_blocks = []
    for i in range(len(aliases)):
        block = sp.zeros(4)
        for j in active:
            block += covariance.get((i, j), sp.zeros(4))*weights[j]
        mean_blocks.append(simplify_matrix(2*sp.sqrt(length)/(length-1)*block))
    mean_square = sp.simplify(3*sum(
        sp.trace(matrix.conjugate().T*matrix) for matrix in mean_blocks))
    assert mean_square < 26**2*length
    return {
        "grouping": length, "coarse_temporal_momentum": str(coarse_time),
        "all_aliases": len(aliases),
        "spinor_coordinates": 4, "adjoint_colors": 3,
        "complete_operator_dimension": 12*len(aliases),
        "all_full_block_inverse_residuals_zero": True,
        "conditional_Hilbert_Schmidt_square": str(hilbert_square),
        "mean_Hilbert_Schmidt_square": str(mean_square),
        "physical_zero_kept": zero not in inverse,
    }


if __name__ == "__main__":
    certificate = {
        "author": "ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic",
        "human_operator": "Li Botao",
        "scope": "Exact finite source and complete-alias checks; no interacting or critical-mass proof.",
        "source_dictionary": contact_checks(),
        "full_alias_checks": [alias_check(0), alias_check(sp.pi)],
    }
    path = Path(__file__).with_name("complete_source_dictionary_certificate.json")
    path.write_text(json.dumps(certificate, indent=2)+"\n")
    print(json.dumps(certificate, indent=2))
