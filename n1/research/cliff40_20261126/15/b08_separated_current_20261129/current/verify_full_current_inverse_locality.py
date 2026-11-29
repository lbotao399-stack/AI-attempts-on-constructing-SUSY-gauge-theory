#!/usr/bin/env python3
"""Three exact algebra checks for the full-current locality proof.

These checks use rational arithmetic and formal noncommutative words.
They do not evaluate a lattice integral, replace a full physical matrix
by a finite example, or check the inherited source-probability theorem.
The written proof supplies those analytic hypotheses and their scope.
"""

from fractions import Fraction


INVERSES = {
    "Dirac": "Dirac_inverse",
    "Dirac_inverse": "Dirac",
    "Dirac_adjoint": "Dirac_inverse_adjoint",
    "Dirac_inverse_adjoint": "Dirac_adjoint",
    "scalar_weight": "scalar_weight_inverse",
    "scalar_weight_inverse": "scalar_weight",
    "complete_current": "complete_current_inverse",
    "complete_current_inverse": "complete_current",
}


def reduce_word(word):
    """Cancel only neighboring inverse pairs; never commute factors."""
    stack = []
    for factor in word:
        if stack and INVERSES.get(stack[-1]) == factor:
            stack.pop()
        else:
            stack.append(factor)
    return tuple(stack)


def normalized(polynomial):
    result = {}
    for word, coefficient in polynomial.items():
        word = reduce_word(word)
        result[word] = result.get(word, Fraction(0)) + coefficient
    return {word: coefficient for word, coefficient in result.items() if coefficient}


def symbol(name):
    return {(name,): Fraction(1)}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for word, coefficient in polynomial.items():
            result[word] = result.get(word, Fraction(0)) + coefficient
    return normalized(result)


def scale(coefficient, polynomial):
    return normalized({word: coefficient * value for word, value in polynomial.items()})


def multiply(*polynomials):
    result = {(): Fraction(1)}
    for polynomial in polynomials:
        terms = {}
        for left, left_coefficient in result.items():
            for right, right_coefficient in polynomial.items():
                word = left + right
                terms[word] = terms.get(word, Fraction(0)) + left_coefficient * right_coefficient
        result = normalized(terms)
    return result


def check_inverse_energy_and_resolvent():
    dirac = symbol("Dirac")
    inverse = symbol("Dirac_inverse")
    adjoint = symbol("Dirac_adjoint")
    inverse_adjoint = symbol("Dirac_inverse_adjoint")
    twice_hermitian_part = add(dirac, adjoint)
    twice_inverse_hermitian_part = add(inverse, inverse_adjoint)

    # These are universal identities in the noncommutative inverse algebra.
    assert multiply(inverse, twice_hermitian_part, inverse_adjoint) == twice_inverse_hermitian_part
    assert multiply(inverse_adjoint, twice_hermitian_part, inverse) == twice_inverse_hermitian_part

    weight = symbol("scalar_weight")
    weight_inverse = symbol("scalar_weight_inverse")
    weighted_dirac = multiply(weight, dirac, weight_inverse)
    weighted_inverse = multiply(weight, inverse, weight_inverse)
    perturbation = add(weighted_dirac, scale(-1, dirac))
    assert multiply(weighted_dirac, weighted_inverse) == {(): Fraction(1)}
    assert multiply(weighted_inverse, weighted_dirac) == {(): Fraction(1)}
    assert add(
        weighted_inverse,
        scale(-1, inverse),
        multiply(inverse, perturbation, weighted_inverse),
    ) == {}
    print("PASS 1: both nonnormal inverse-energy identities and the exact weighted resolvent identity")


def check_signed_source_energy_constants():
    # For 0<u<=1 and eta<=u^2/650, eta/[u(1-eta)]<=u/649.
    assert Fraction(1) - Fraction(1, 650) == Fraction(649, 650)
    assert Fraction(32, 649) < Fraction(1, 2)
    assert Fraction(1) / (1 - Fraction(32, 649)) == Fraction(649, 617) < 2

    # Eight full oriented hopping terms, rho=u/512, and exp(rho)-1<=2rho.
    assert 8 * 2 * Fraction(1, 512) == Fraction(1, 32)
    assert Fraction(1, 32) * 2 == Fraction(1, 16)
    assert Fraction(1) / (1 - Fraction(1, 16)) == Fraction(16, 15) < 2

    # The two distinct inverse-energy orders each contribute sqrt(2/u).
    # After the resolvent bound, the pointwise quadratic comparison is 1/8.
    assert Fraction(1, 32) * 2 * 2 == Fraction(1, 8)
    # Restore the ORIGINAL signed good energy, then absorb the ENTIRE source difference.
    assert Fraction(1, 8) * 2 == Fraction(1, 4)
    assert Fraction(1, 4) / (1 - Fraction(1, 650)) == Fraction(325, 1298) < Fraction(1, 2)
    print("PASS 2: signed-source energy absorption and all fixed-rate constants")


def check_complete_inverse_similarity_and_running_coupling():
    weight = symbol("scalar_weight")
    weight_inverse = symbol("scalar_weight_inverse")
    current = symbol("complete_current")
    current_inverse = symbol("complete_current_inverse")
    weighted_current = multiply(weight, current, weight_inverse)
    weighted_current_inverse = multiply(weight, current_inverse, weight_inverse)
    assert multiply(weighted_current, weighted_current_inverse) == {(): Fraction(1)}
    assert multiply(weighted_current_inverse, weighted_current) == {(): Fraction(1)}

    # Exact factors multiplying exp(1)*pi*49^4/3; beta=4 log N.
    assert 2 * 2**36 == 2**37
    assert 4 * 2**37 == 2**39
    assert Fraction(1, 512) < Fraction(1, 64)
    # rho=u/512=c_26/(512 log N), so the reciprocal lattice length is exact.
    assert Fraction(1, 512) * 512 == 1
    print("PASS 3: full inverse similarity, coercivity prefactors, and exact running-coupling substitution")


if __name__ == "__main__":
    check_inverse_energy_and_resolvent()
    check_signed_source_energy_constants()
    check_complete_inverse_similarity_and_running_coupling()
    print("3 exact algebra groups passed; no finite-regulator integral was executed.")
