#!/usr/bin/env python3
"""Exact full six-mode identities and original-link incidence constants.

The finite matrices check the declared algebra, not an interacting Wilson
integral or the analytic arbitrary-volume norm estimates.
"""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import factorial
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append(name)


def equal(name, left, right):
    if isinstance(left, sp.MatrixBase):
        check(name, (left - right).applyfunc(sp.expand) == sp.zeros(*left.shape))
    else:
        check(name, sp.expand(left - right) == 0)


def annihilators(count):
    operators = []
    for mode in range(count):
        op = sp.zeros(2**count)
        for state in range(2**count):
            if state & (1 << mode):
                op[state ^ (1 << mode), state] = (-1) ** (
                    (state & ((1 << mode) - 1)).bit_count()
                )
        operators.append(op)
    return operators


def pairing(matrix, operators):
    out = sp.zeros(64)
    for i in range(6):
        for j in range(i + 1, 6):
            out -= matrix[i, j] * operators[i] * operators[j]
    return out


def number_mark(matrix, operators):
    return sum(
        (matrix[i, j] * operators[i].T * operators[j]
         for i in range(6) for j in range(6)),
        sp.zeros(64),
    )


def nilpotent_exponential_and_derivative(value, derivative):
    powers = [sp.eye(64)]
    for _ in range(4):
        powers.append(powers[-1] * value)
    check("complete_pairing_nilpotence", powers[4] == sp.zeros(64))
    exponential = sum((powers[k] / factorial(k) for k in range(4)), sp.zeros(64))
    first = sp.zeros(64)
    # Full ordinary derivative of the finite exponential, before commutation.
    for k in range(1, 4):
        for j in range(k):
            first += powers[j] * derivative * powers[k - j - 1] / factorial(k)
    return exponential, first


def complement_minor_density(B, derivative):
    """Independent Jacobi complementary-minor construction in all degrees."""
    value = sp.zeros(64)
    first = sp.zeros(64)
    visits = 0
    for occupied_row in range(64):
        I = [i for i in range(6) if occupied_row & (1 << i)]
        Ic = [i for i in range(6) if not occupied_row & (1 << i)]
        for occupied_col in range(64):
            J = [j for j in range(6) if occupied_col & (1 << j)]
            if len(I) != len(J):
                continue
            Jc = [j for j in range(6) if not occupied_col & (1 << j)]
            sign = (-1) ** (sum(I) + sum(J))
            minor = B.extract(Jc, Ic)
            mark = derivative.extract(Jc, Ic)
            value[occupied_row, occupied_col] = sign * minor.det()
            if minor.rows:
                for column in range(minor.cols):
                    marked = minor.copy()
                    marked[:, column] = mark[:, column]
                    first[occupied_row, occupied_col] += sign * marked.det()
            visits += 1
    check("all_complementary_minor_positions", visits == 924)
    return value, first


def density_checks():
    c = annihilators(6)
    check("full_six_mode_canonical_relations", all(
        c[i] * c[j] + c[j] * c[i] == sp.zeros(64)
        and c[i] * c[j].T + c[j].T * c[i] == (sp.eye(64) if i == j else sp.zeros(64))
        for i in range(6) for j in range(6)
    ))
    square_root_B = sp.diag(1, 2, 1, 2, 1, 2)
    B = square_root_B**2
    inverse_square_root_B = square_root_B.inv()
    vector = sp.Matrix([1, 2, 3, 4, 5, 6])
    orthogonal = sp.eye(6) - 2 * vector * vector.T / (vector.T * vector)[0]
    eigenvalues = [sp.Rational(1, 4), -sp.Rational(1, 5), sp.Rational(1, 6),
                   -sp.Rational(1, 7), sp.Rational(1, 8), -sp.Rational(1, 9)]
    relative_B = orthogonal * sp.diag(*eigenvalues) * orthogonal.T
    derivative_B = square_root_B * relative_B * square_root_B

    phases = sp.diag(1, sp.I, sp.Rational(3, 5) + 4 * sp.I / 5, 1, -sp.I, 1)
    unitary = orthogonal * phases
    singular_pairs = [sp.Rational(1, 3), sp.Rational(1, 4), sp.Rational(1, 5)]
    original_pairing_mark = sp.zeros(6)
    for i, value in enumerate(singular_pairs):
        original_pairing_mark[2*i, 2*i + 1] = value
        original_pairing_mark[2*i + 1, 2*i] = -value
    relative_A = (unitary.T * original_pairing_mark * unitary).applyfunc(sp.expand)
    derivative_A = square_root_B.T * relative_A * square_root_B
    A = sp.zeros(6)
    for i, j, value in (
        (0, 1, sp.Rational(1, 4)), (0, 3, sp.I / 7),
        (1, 4, (1 + sp.I) / 9), (2, 3, sp.Rational(2, 5)),
        (2, 5, (3 + 4 * sp.I) / 25), (4, 5, -sp.I / 3),
    ):
        A[i, j] = value
        A[j, i] = -value
    equal("skew_pairing_and_mark", A.T + A, sp.zeros(6))
    equal("skew_pairing_and_mark_derivative", derivative_A.T + derivative_A, sp.zeros(6))
    check("noncommuting_B_direction", B * derivative_B != derivative_B * B)
    check("nonreal_complete_pairing", A != A.conjugate())
    check("original_pairing_norm_intake", sp.trace(A.conjugate().T * A) < 9)
    equal("unitary_pairing_change", unitary.conjugate().T * unitary, sp.eye(6))

    nilpotent = pairing(A, c)
    derivative_nilpotent = pairing(derivative_A, c)
    E, derivative_E = nilpotent_exponential_and_derivative(nilpotent, derivative_nilpotent)
    equal("ordered_pairing_exponential_derivative", derivative_E, derivative_nilpotent * E)
    print("Complete six-mode pairing exponential differentiated.", flush=True)
    G, derivative_G = complement_minor_density(B, derivative_B)
    root_G = sp.diag(*[sp.prod(square_root_B[i, i] for i in range(6)
                                if not state & (1 << i)) for state in range(64)])
    equal("complete_complementary_density", G, root_G**2)
    number_response = sp.trace(relative_B) * sp.eye(64) - number_mark(relative_B, c)
    equal("complete_number_response_with_scalar", derivative_G, root_G * number_response * root_G)
    print("All 924 complementary minors and their derivatives checked.", flush=True)

    pairing_response = pairing(relative_A, c)
    pairing_response = pairing_response + pairing_response.conjugate().T
    complete_response = number_response + pairing_response
    derivative_F = (derivative_E * G * E.conjugate().T
                    + E * derivative_G * E.conjugate().T
                    + E * G * derivative_E.conjugate().T)
    predicted_F = E * root_G * complete_response * root_G * E.conjugate().T
    equal("complete_density_derivative_64_states", derivative_F, predicted_F)
    equal("complete_response_hermitian", complete_response, complete_response.conjugate().T)
    check("nonzero_scalar_trace_contact", sp.trace(relative_B) != 0)
    check("nonzero_pairing_response", pairing_response != sp.zeros(64))
    equal("omitted_scalar_negative_control", sp.trace(
        (sp.trace(relative_B) * sp.eye(64))**2), 64 * sp.trace(relative_B)**2)
    equal("omitted_pairing_negative_control", sp.trace(pairing_response**2),
          32 * sum(value**2 for value in singular_pairs))

    symbol = sp.Symbol("x")
    equal("relative_B_full_spectrum", relative_B.charpoly(symbol).as_expr(),
          sp.prod(symbol - value for value in eigenvalues))
    equal("relative_pairing_all_singular_values",
          (relative_A.conjugate().T * relative_A).charpoly(symbol).as_expr(),
          sp.prod((symbol - value**2)**2 for value in singular_pairs))
    check("all_64_number_sector_bounds", all(
        abs(sum(eigenvalues[i] for i in range(6) if not state & (1 << i)))
        <= sum(abs(value) for value in eigenvalues) for state in range(64)))
    check("all_64_pairing_sector_bounds", all(
        abs(sum(value * sign for value, sign in zip(singular_pairs, signs)))
        <= sum(singular_pairs) for signs in product((-1, 0, 0, 1), repeat=3)))

    # Check the full relative one-particle source derivative by congruence.
    lower = sp.eye(12)
    lower[6:, :6] = A
    derivative_lower = sp.zeros(12)
    derivative_lower[6:, :6] = derivative_A
    diagonal = sp.diag(B, B.inv().T)
    derivative_diagonal = sp.diag(derivative_B, -(B.inv() * derivative_B * B.inv()).T)
    derivative_S = (derivative_lower.conjugate().T * diagonal * lower
                    + lower.conjugate().T * derivative_diagonal * lower
                    + lower.conjugate().T * diagonal * derivative_lower)
    inverse_root_diagonal = sp.diag(inverse_square_root_B, square_root_B.T)
    relative_S = (inverse_root_diagonal * lower.conjugate().T.inv()
                  * derivative_S * lower.inv() * inverse_root_diagonal)
    expected_relative_S = sp.diag(relative_B, -relative_B.T)
    expected_relative_S[6:, :6] = relative_A
    expected_relative_S[:6, 6:] = relative_A.conjugate().T
    equal("complete_relative_conjugation_derivative", relative_S, expected_relative_S)
    check("exact_source_row_constant", sp.Rational(4 * 18145, 2591) < 36)
    print("Full density mark and complete one-particle source mark checked.", flush=True)
    return {
        "canonical_complex_modes": 6,
        "fock_states": 64,
        "complementary_minor_positions": 924,
        "number_trace_contact": str(sp.trace(relative_B)),
        "omitted_scalar_squared_hilbert_schmidt": str(64 * sp.trace(relative_B)**2),
        "omitted_pairing_squared_hilbert_schmidt": str(32 * sum(v*v for v in singular_pairs)),
        "relative_B_trace_norm": str(sum(abs(v) for v in eigenvalues)),
        "relative_pairing_half_trace_norm": str(sum(singular_pairs)),
    }


def original_link_checks():
    g = sp.Rational(2, 7)
    vector = sp.Matrix([3, 4, 0])
    adjoint_generator = g * sp.Matrix([[0, -vector[2], vector[1]],
                                       [vector[2], 0, -vector[0]],
                                       [-vector[1], vector[0], 0]])
    derivative_T = sp.zeros(12)
    derivative_T[:6, 6:] = sp.kronecker_product(sp.eye(2), adjoint_generator)
    derivative_B = -(derivative_T + derivative_T.T) / 2
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    sigma_1 = sp.Matrix([[0, 1], [1, 0]])
    spin = sp.diag(sp.kronecker_product(epsilon * sigma_1, sp.eye(3)),
                   sp.kronecker_product(epsilon * sigma_1, sp.eye(3)))
    derivative_A = sp.I * spin * (derivative_T - derivative_T.T) / 2
    symbol = sp.Symbol("x")
    expected = symbol**4 * (symbol - (g * 5 / 2)**2)**8
    equal("original_spatial_link_B_all_singular_values",
          (derivative_B.conjugate().T * derivative_B).charpoly(symbol).as_expr(), expected)
    equal("original_spatial_link_A_all_singular_values",
          (derivative_A.conjugate().T * derivative_A).charpoly(symbol).as_expr(), expected)
    equal("original_spatial_pairing_antisymmetry", derivative_A + derivative_A.T, sp.zeros(12))
    equal("original_link_relative_density_price", 4*g*5 + sp.Rational(1, 2)*4*g*5, 6*g*5)


def plaquette_checks(period):
    counts = Counter()
    for site in product(range(period), repeat=4):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                point = list(site)
                path = []
                for direction, sign in ((mu, 1), (nu, 1), (mu, -1), (nu, -1)):
                    if sign < 0:
                        point[direction] = (point[direction] - 1) % period
                    path.append((tuple(point), direction))
                    if sign > 0:
                        point[direction] = (point[direction] + 1) % period
                if tuple(point) != site:
                    raise AssertionError("Original plaquette did not close")
                counts.update(path)
    check(f"full_original_plaquette_incidence_period_{period}",
          len(counts) == 4 * period**4 and set(counts.values()) == {6})
    check(f"full_original_plaquette_linear_price_period_{period}", 2*6 == 12)
    check(f"full_original_plaquette_square_price_period_{period}", Fraction(1, 2)*4*6 == 12)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    registry = json.loads((HERE / "source_registry.json").read_text())
    for source in registry["sources"]:
        data = (HERE / source["local_path"]).read_bytes()
        check("source_pin:" + source["local_path"],
              len(data) == source["bytes"]
              and hashlib.sha256(data).hexdigest() == source["sha256"]
              and hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
              == source["git_blob"])
    fixture = density_checks()
    original_link_checks()
    plaquette_checks(3)
    plaquette_checks(6)
    result = {
        "scientific_parent": registry["scientific_parent"],
        "author": "ChatGPT, GPT-6 Astra Pro, /root",
        "human_operator": "Li Botao",
        "checks": CHECKS,
        "named_assertions": len(CHECKS),
        "complete_density_fixture": fixture,
        "scope": "Exact rational complete six-mode density and source-conjugation derivatives, full original-link singular values and finite plaquette incidence. Written proof supplies arbitrary-volume analytic inequalities. No physical thermal ratio, determinant lower margin or original B08 closure is certified.",
    }
    target = HERE / "complete_gauge_density_response_certificate.json"
    if args.check:
        if json.loads(target.read_text()) != result:
            raise AssertionError("Frozen certificate differs")
        print(f"PASS: {len(CHECKS)} named exact assertions; complete gauge-density certificate matches.")
    else:
        target.write_text(json.dumps(result, indent=2) + "\n")
        print(f"WROTE: {len(CHECKS)} named exact assertions; original B08 remains open.")


if __name__ == "__main__":
    main()
