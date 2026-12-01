#!/usr/bin/env python3
"""Exact algebra for the local, gauge-compatible quartic construction.

Run independently with ``python -I -B n1/local_quartic_completion.py``.

This verifies the analytic Hadamard and curl contractions on polynomial
coefficient generators, the symmetric-jet/curvature decomposition, and the
graded contracting identity for differentiated gauge ghosts.  Coefficients
are rational throughout.  Negative controls omit a required contraction
factor and fail as they should.

The finite calculations do not replace the analytic-module and normal-
convergence proofs in local_quartic_completion.md.  They are not a claim
that a finite momentum sample establishes a Ward identity.  The complete
quartic identity follows there from one covariant field map; the separate
graded pullback verifier checks its chain rule on the SU(2) action.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb

import sympy as sp


p = sp.symbols("p0:4")
q = sp.symbols("q0:4")


def zero(expression):
    return sp.expand(expression) == 0


def scaled_integral(expression, variables, weight):
    """Integral_0^1 t^weight expression(t*variables) dt, exactly."""
    polynomial = sp.Poly(sp.expand(expression), *variables)
    result = 0
    for exponents, coefficient in polynomial.terms():
        result += coefficient * sp.prod(
            variable**exponent
            for variable, exponent in zip(variables, exponents)
        ) / (sum(exponents) + weight + 1)
    return sp.expand(result)


def curl_primitive(vector, variables):
    """K[rho,nu] with sum_rho p[rho] K[rho,nu] = vector[nu]."""
    return sp.Matrix(
        4,
        4,
        lambda rho, nu: scaled_integral(
            sp.diff(vector[nu], variables[rho])
            - sp.diff(vector[rho], variables[nu]),
            variables,
            1,
        ),
    )


def monomials(variables, maximum_degree):
    result = []
    for degree in range(maximum_degree + 1):
        for indices in combinations_with_replacement(range(len(variables)), degree):
            result.append(sp.prod(variables[index] for index in indices))
    return result


def verify_hadamard_and_curl():
    spectator = 1 + q[0] - 2 * q[1] * q[2]
    scalar = spectator * sum(
        (index + 1) * monomial
        for index, monomial in enumerate(monomials(p, 5))
        if monomial != 1
    )
    primitive = [
        scaled_integral(sp.diff(scalar, variable), p, 0) for variable in p
    ]
    assert zero(sum(p[mu] * primitive[mu] for mu in range(4)) - scalar)

    generators = 0
    for rho, nu in combinations(range(4), 2):
        for monomial in monomials(p, 2):
            antisymmetric = sp.zeros(4)
            antisymmetric[rho, nu] = monomial * spectator
            antisymmetric[nu, rho] = -monomial * spectator
            vector = antisymmetric.T * sp.Matrix(p)
            assert zero((sp.Matrix(p).T * vector)[0])
            recovered = curl_primitive(vector, p).T * sp.Matrix(p)
            assert all(zero(recovered[mu] - vector[mu]) for mu in range(4))
            generators += 1

    # A vector constant in p is not transverse.  The curl homotopy must
    # not silently manufacture a primitive for it.
    wrong_vector = sp.Matrix([1, 0, 0, 0])
    wrong_recovery = curl_primitive(wrong_vector, p).T * sp.Matrix(p)
    assert wrong_recovery != wrong_vector
    assert generators == 6 * comb(6, 4)
    return generators


def verify_independent_double_curl():
    pairs = list(combinations(range(4), 2))
    tensor = sp.zeros(4)
    for left_index, (alpha, mu) in enumerate(pairs):
        left = sp.zeros(4)
        left[alpha, mu], left[mu, alpha] = 1, -1
        left_vector = left.T * sp.Matrix(p)
        for right_index, (beta, nu) in enumerate(pairs):
            right = sp.zeros(4)
            right[beta, nu], right[nu, beta] = 1, -1
            right_vector = right.T * sp.Matrix(q)
            coefficient = (
                (-1) ** (left_index + right_index)
                * (left_index + 1)
                * (right_index + 2)
                * (1 + p[(left_index + right_index) % 4]
                   + q[(left_index + 2 * right_index) % 4])
            )
            tensor += coefficient * left_vector * right_vector.T
    tensor = tensor.applyfunc(sp.expand)
    assert all(zero(entry) for entry in sp.Matrix(p).T * tensor)
    assert all(zero(entry) for entry in tensor * sp.Matrix(q))

    first = [curl_primitive(tensor[:, nu], p) for nu in range(4)]
    second = {}
    for alpha in range(4):
        for mu in range(4):
            second[alpha, mu] = curl_primitive(
                [first[nu][alpha, mu] for nu in range(4)], q
            )
    recovered = sp.Matrix(
        4,
        4,
        lambda mu, nu: sum(
            p[alpha] * q[beta] * second[alpha, mu][beta, nu]
            for alpha in range(4)
            for beta in range(4)
        ),
    )
    assert all(zero(entry) for entry in recovered - tensor)
    return 16


def cleaned(dictionary):
    return {key: value for key, value in dictionary.items() if value}


def add_term(dictionary, key, coefficient):
    dictionary[key] += coefficient


def jet_gamma(jet_polynomial):
    result = defaultdict(Fraction)
    for (component, derivatives), coefficient in jet_polynomial.items():
        add_term(result, tuple(sorted((component,) + derivatives)), coefficient)
    return cleaned(result)


def verify_connection_jets():
    checked = 0
    for order in range(7):
        for derivatives in combinations_with_replacement(range(4), order):
            for mu in range(4):
                original = {(mu, derivatives): Fraction(1)}
                symmetric = defaultdict(Fraction)
                curvature = defaultdict(Fraction)
                denominator = Fraction(1, order + 1)
                add_term(symmetric, (mu, derivatives), denominator)
                for position, alpha in enumerate(derivatives):
                    remaining = derivatives[:position] + derivatives[position + 1:]
                    exchanged = (alpha, tuple(sorted((mu,) + remaining)))
                    add_term(symmetric, exchanged, denominator)
                    add_term(curvature, (mu, derivatives), denominator)
                    add_term(curvature, exchanged, -denominator)
                total = defaultdict(Fraction, symmetric)
                for key, coefficient in curvature.items():
                    add_term(total, key, coefficient)
                assert cleaned(total) == original
                assert jet_gamma(symmetric) == {
                    tuple(sorted((mu,) + derivatives)): Fraction(1)
                }
                assert not jet_gamma(curvature)
                checked += 1
    assert checked == 4 * comb(10, 4)
    # At derivative order one, dropping 1/(n+1) produces twice the ghost.
    unnormalized = {(0, (1,)): Fraction(1), (1, (0,)): Fraction(1)}
    assert jet_gamma(unnormalized) == {(0, 1): Fraction(2)}
    return checked


# The following algebra has three symmetric-jet/differentiated-ghost
# pairs and two curvature spectators.  Ghost 0 is undifferentiated.
# Even variables are (S0,S1,S2,K0,K1); odd masks encode (c0,c1,c2,c3).
EVEN_COUNT = 5
PAIR_COUNT = 3
ODD_COUNT = 4


def exterior_left_sign(bit, mask):
    return -1 if (mask & ((1 << bit) - 1)).bit_count() % 2 else 1


def gamma(polynomial):
    result = defaultdict(Fraction)
    for (powers, mask), coefficient in polynomial.items():
        for index in range(PAIR_COUNT):
            if not powers[index] or mask & (1 << (index + 1)):
                continue
            changed = list(powers)
            changed[index] -= 1
            add_term(
                result,
                (tuple(changed), mask | (1 << (index + 1))),
                coefficient * powers[index] * exterior_left_sign(index + 1, mask),
            )
    return cleaned(result)


def homotopy(polynomial, normalize=True):
    result = defaultdict(Fraction)
    for (powers, mask), coefficient in polynomial.items():
        count = sum(powers[:PAIR_COUNT]) + (mask >> 1).bit_count()
        if not count:
            continue
        for index in range(PAIR_COUNT):
            bit = index + 1
            if not mask & (1 << bit):
                continue
            changed = list(powers)
            changed[index] += 1
            denominator = count if normalize else 1
            add_term(
                result,
                (tuple(changed), mask ^ (1 << bit)),
                coefficient * Fraction(exterior_left_sign(bit, mask), denominator),
            )
    return cleaned(result)


def polynomial_add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for key, coefficient in polynomial.items():
            add_term(result, key, coefficient)
    return cleaned(result)


def verify_graded_contraction():
    checked = 0
    negative_controls = 0
    for powers in product(range(4), repeat=EVEN_COUNT):
        for mask in range(1 << ODD_COUNT):
            if sum(powers) + mask.bit_count() > 3:
                continue
            monomial = {(powers, mask): Fraction(1)}
            count = sum(powers[:PAIR_COUNT]) + (mask >> 1).bit_count()
            expected = monomial if count else {}
            recovered = polynomial_add(
                gamma(homotopy(monomial)), homotopy(gamma(monomial))
            )
            assert recovered == expected
            assert not gamma(gamma(monomial))
            unnormalized = polynomial_add(
                gamma(homotopy(monomial, normalize=False)),
                homotopy(gamma(monomial), normalize=False),
            )
            if count > 1:
                assert unnormalized != expected
                negative_controls += 1
            checked += 1
    assert negative_controls > 0
    return checked, negative_controls


def main():
    curl_generators = verify_hadamard_and_curl()
    double_entries = verify_independent_double_curl()
    connection_jets = verify_connection_jets()
    contraction_monomials, negative_controls = verify_graded_contraction()
    print("PASS: exact analytic-primitive algebra")
    print(f"  transverse curl generators: {curl_generators}")
    print(f"  independent double-curl tensor entries: {double_entries}")
    print(f"  symmetric/curvature jet decompositions: {connection_jets}")
    print(f"  graded contraction monomials: {contraction_monomials}")
    print(f"  omitted-count negative controls: {negative_controls}")
    print("  analytic module exactness and convergence: proved in the document")


if __name__ == "__main__":
    main()
