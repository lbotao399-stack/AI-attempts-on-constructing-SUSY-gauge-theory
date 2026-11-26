#!/usr/bin/env python3
"""Exact finite replay for the complete stationary scalar-action identities.

Human operator: Li Botao. AI author: GPT-6 Astra Pro, curved_scalar agent.
Issue 104; scientific input 510b290145227725715cff8cd36b0842652beb48.

The example retains four full SU(2) intermediate links and four full
SU(2) terminal links: 12 + 12 independent Pauli coordinates. Its action
is a sum of complete positive compact distance and plaquette atoms.
All arithmetic is rational. Every displayed jet coefficient is exact;
finite jets are verification data, not a replacement for the analytic
all-degree proof or for the actual 81-path normalized reference.
"""

from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
INPUT = "510b290145227725715cff8cd36b0842652beb48"
ORDER = 6
DIMENSION = 12
ZERO = (F(0),) * (ORDER + 1)
ONE = (F(1),) + (F(0),) * ORDER
QZERO = (ZERO,) * 4
QONE = (ONE, ZERO, ZERO, ZERO)


def constant(value):
    return (F(value),) + (F(0),) * ORDER


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def scale(value, coefficient):
    return tuple(coefficient * a for a in value)


def subtract(left, right):
    return add(left, scale(right, -1))


def multiply(left, right):
    out = [F(0)] * (ORDER + 1)
    for i, a in enumerate(left):
        if a:
            for j in range(ORDER + 1 - i):
                if right[j]:
                    out[i + j] += a * right[j]
    return tuple(out)


def psum(values):
    out = ZERO
    for value in values:
        out = add(out, value)
    return out


def qadd(left, right):
    return tuple(add(a, b) for a, b in zip(left, right))


def qscale(value, coefficient):
    return tuple(scale(a, coefficient) for a in value)


def qmul(left, right):
    # The literal Pauli convention U = q0 I + i q_a sigma_a.
    # Thus the vector cross-product term carries a minus sign.
    a, b, c, d = left
    e, f, g, h = right
    return (
        subtract(multiply(a, e),
                 psum([multiply(b, f), multiply(c, g), multiply(d, h)])),
        psum([multiply(a, f), multiply(b, e),
              scale(multiply(c, h), -1), multiply(d, g)]),
        psum([multiply(a, g), multiply(c, e),
              scale(multiply(d, f), -1), multiply(b, h)]),
        psum([multiply(a, h), multiply(d, e),
              scale(multiply(b, g), -1), multiply(c, f)]),
    )


def qinverse(value):
    return (value[0],) + tuple(scale(a, -1) for a in value[1:])


def radial_series(squared_radius, sine, derivative):
    """Exact jet of cos(sqrt(s)/2), or sin(sqrt(s)/2)/sqrt(s)."""
    value = ZERO
    power = ONE
    for n in range(ORDER // 2 + 1):
        original = n + derivative
        if sine:
            coefficient = F((-1) ** original,
                            2 ** (2 * original + 1)
                            * factorial(2 * original + 1))
        else:
            coefficient = F((-1) ** original,
                            2 ** (2 * original) * factorial(2 * original))
        coefficient *= F(factorial(original), factorial(n))
        value = add(value, scale(power, coefficient))
        power = multiply(power, squared_radius)
    return value


def link_jet(angles, second=False):
    squared_radius = psum(multiply(x, x) for x in angles)
    cosine = radial_series(squared_radius, False, 0)
    sine = radial_series(squared_radius, True, 0)
    cosine_first = radial_series(squared_radius, False, 1)
    sine_first = radial_series(squared_radius, True, 1)
    value = (cosine,) + tuple(multiply(sine, x) for x in angles)
    first = []
    for j in range(3):
        first.append((scale(multiply(angles[j], cosine_first), 2),) +
                     tuple(add(scale(multiply(multiply(angles[j], sine_first),
                                                angles[a]), 2),
                               sine if a == j else ZERO)
                           for a in range(3)))
    if not second:
        return value, first, None
    cosine_second = radial_series(squared_radius, False, 2)
    sine_second = radial_series(squared_radius, True, 2)
    hessian = []
    for j in range(3):
        row = []
        for l in range(3):
            scalar = scale(multiply(multiply(angles[j], angles[l]),
                                    cosine_second), 4)
            if j == l:
                scalar = add(scalar, scale(cosine_first, 2))
            vector = []
            for a in range(3):
                component = scale(multiply(
                    multiply(multiply(angles[j], angles[l]), sine_second),
                    angles[a]), 4)
                if j == l:
                    component = add(component,
                                    scale(multiply(sine_first, angles[a]), 2))
                if a == l:
                    component = add(component,
                                    scale(multiply(angles[j], sine_first), 2))
                if a == j:
                    component = add(component,
                                    scale(multiply(angles[l], sine_first), 2))
                vector.append(component)
            row.append((scalar,) + tuple(vector))
        hessian.append(row)
    return value, first, hessian


def inverse_jet(jet):
    value, first, hessian = jet
    return (qinverse(value), [qinverse(x) for x in first],
            None if hessian is None else
            [[qinverse(x) for x in row] for row in hessian])


def word_product(factors, replacements=None):
    replacements = {} if replacements is None else replacements
    out = QONE
    for position, (jet, _) in enumerate(factors):
        out = qmul(out, replacements.get(position, jet[0]))
    return out


def compact_action(intermediate, terminal, plaquette_coefficient,
                   hessian=False):
    """Return value, all 12 intermediate gradients, and full Hessian.

    A = sum_l (2-Tr U_l) + 2 sum_l (2-Tr U_l V_l^-1)
        + c (2-Tr U_0 U_1 U_2^-1 U_3^-1).
    Every atom is nonnegative on real compact links; c in [0,1]
    performs a whole positive-plaquette cut. The on-sites remain.
    """
    fine = [link_jet(intermediate[3 * l:3 * l + 3], hessian)
            for l in range(4)]
    coarse = [link_jet(terminal[3 * l:3 * l + 3], False)
              for l in range(4)]
    atoms = []
    for l in range(4):
        atoms.append((F(1), [(fine[l], l)]))
        atoms.append((F(2), [(fine[l], l),
                            (inverse_jet(coarse[l]), None)]))
    atoms.append((plaquette_coefficient,
                  [(fine[0], 0), (fine[1], 1),
                   (inverse_jet(fine[2]), 2),
                   (inverse_jet(fine[3]), 3)]))
    value = ZERO
    gradient = [ZERO for _ in range(DIMENSION)]
    full_hessian = ([[ZERO for _ in range(DIMENSION)]
                     for _ in range(DIMENSION)] if hessian else None)
    for coefficient, factors in atoms:
        if not coefficient:
            continue
        value = add(value, scale(subtract(constant(2),
                                          scale(word_product(factors)[0], 2)),
                                  coefficient))
        for p, (jet, link) in enumerate(factors):
            if link is None:
                continue
            for a in range(3):
                i = 3 * link + a
                derivative = word_product(factors, {p: jet[1][a]})[0]
                gradient[i] = add(gradient[i], scale(derivative, -2 * coefficient))
                if hessian:
                    for b in range(3):
                        j = 3 * link + b
                        second = word_product(factors, {p: jet[2][a][b]})[0]
                        full_hessian[i][j] = add(
                            full_hessian[i][j], scale(second, -2 * coefficient))
                    for q in range(p + 1, len(factors)):
                        other, other_link = factors[q]
                        if other_link is None:
                            continue
                        for b in range(3):
                            j = 3 * other_link + b
                            second = word_product(
                                factors, {p: jet[1][a], q: other[1][b]})[0]
                            contribution = scale(second, -2 * coefficient)
                            full_hessian[i][j] = add(full_hessian[i][j], contribution)
                            full_hessian[j][i] = add(full_hessian[j][i], contribution)
    return value, gradient, full_hessian


def dot(left, right):
    return sum((a * b for a, b in zip(left, right)), F(0))


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def inverse(matrix):
    size = len(matrix)
    rows = [list(row) + [F(int(i == j)) for j in range(size)]
            for i, row in enumerate(matrix)]
    for column in range(size):
        pivot = next(i for i in range(column, size) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [entry / divisor for entry in rows[column]]
        for i in range(size):
            if i != column and rows[i][column]:
                coefficient = rows[i][column]
                rows[i] = [a - coefficient * b
                           for a, b in zip(rows[i], rows[column])]
    assert all(rows[i][j] == int(i == j)
               for i in range(size) for j in range(size))
    return [row[size:] for row in rows]


def polynomial_dot(left, right):
    return psum(multiply(a, b) for a, b in zip(left, right))


def polynomial_matvec(matrix, vector):
    return [polynomial_dot(row, vector) for row in matrix]


def solve_polynomial_matrix(matrix, vector):
    base_inverse = inverse([[entry[0] for entry in row] for row in matrix])
    answer = [[F(0)] * (ORDER + 1) for _ in range(DIMENSION)]
    for degree in range(ORDER + 1):
        remainder = [vector[i][degree] - sum(
            (matrix[i][j][ell] * answer[j][degree - ell]
             for j in range(DIMENSION) for ell in range(1, degree + 1)), F(0))
            for i in range(DIMENSION)]
        coefficient = matvec(base_inverse, remainder)
        for i in range(DIMENSION):
            answer[i][degree] = coefficient[i]
    answer = [tuple(row) for row in answer]
    assert polynomial_matvec(matrix, answer) == vector
    return answer


def terminal_direction(seed):
    out = []
    value = seed
    for _ in range(DIMENSION):
        value = (17 * value + 11) % 43
        out.append(F(2 * value - 43, 47))
    assert all(out)
    return out


def stationary_case(coefficient, direction):
    zero = [ZERO for _ in range(DIMENSION)]
    _, flat_gradient, flat_hessian = compact_action(zero, zero, coefficient, True)
    assert flat_gradient == zero
    flat = [[entry[0] for entry in row] for row in flat_hessian]
    signs = (1, 1, -1, -1)
    expected = [[F(3, 2) * int(i == j)
                 + coefficient * F(signs[i // 3] * signs[j // 3], 2)
                 * int(i % 3 == j % 3)
                 for j in range(DIMENSION)] for i in range(DIMENSION)]
    assert flat == expected
    # The exact full matrix is 3/2 I plus three positive rank-one blocks.
    # The zero eigen-directions of the plaquette term remain present.
    flat_inverse = inverse(flat)
    terminal = [(F(0), q) + (F(0),) * (ORDER - 1) for q in direction]
    intermediate = [[F(0)] * (ORDER + 1) for _ in range(DIMENSION)]
    for degree in range(1, ORDER):
        _, gradient, _ = compact_action(intermediate, terminal, coefficient)
        update = matvec(flat_inverse, [-row[degree] for row in gradient])
        for i in range(DIMENSION):
            intermediate[i][degree] = update[i]
    intermediate = [tuple(row) for row in intermediate]
    value, gradient, _ = compact_action(intermediate, terminal, coefficient)
    assert all(row[degree] == 0 for row in gradient for degree in range(ORDER))
    first = [row[1] for row in intermediate]
    assert first == matvec(flat_inverse, direction)
    schur_applied = [q - u for q, u in zip(direction, first)]
    assert value[2] == dot(direction, schur_applied) / 2
    linear_intermediate = [(F(0), x) + (F(0),) * (ORDER - 1) for x in first]
    linear_value = compact_action(linear_intermediate, terminal, coefficient)[0]
    assert value[3] == linear_value[3]
    second = [row[2] for row in intermediate]
    quartic_difference = linear_value[4] - value[4]
    assert quartic_difference == dot(second, matvec(flat, second)) / 2
    if coefficient:
        assert any(second)
        assert quartic_difference > 0
    return intermediate, terminal, value, {
        "plaquette_cut_coefficient": str(coefficient),
        "intermediate_coordinates": DIMENSION,
        "terminal_coordinates": DIMENSION,
        "stationarity_coefficients_checked": DIMENSION * ORDER,
        "quadratic_stationary_coefficient": str(value[2]),
        "cubic_stationary_coefficient": str(value[3]),
        "quartic_error_if_stationary_map_is_replaced_by_its_linear_part":
            str(quartic_difference),
    }


def cut_comparison(uncut, cut, coefficient):
    uncut_intermediate, terminal, uncut_value, _ = uncut
    cut_intermediate, _, cut_value, _ = cut
    common_value, force, hessian = compact_action(
        uncut_intermediate, terminal, coefficient, True)
    force_inverse = solve_polynomial_matrix(hessian, force)
    displacement = [subtract(a, b)
                    for a, b in zip(cut_intermediate, uncut_intermediate)]
    completed_error = [add(a, b) for a, b in zip(displacement, force_inverse)]
    deleted_value = subtract(uncut_value, common_value)
    force_gain = scale(polynomial_dot(force, force_inverse), F(1, 2))
    displacement_cost = scale(polynomial_dot(
        completed_error, polynomial_matvec(hessian, completed_error)), F(1, 2))
    cubic_remainder = subtract(
        subtract(subtract(cut_value, common_value),
                 polynomial_dot(force, displacement)),
        scale(polynomial_dot(displacement,
                             polynomial_matvec(hessian, displacement)), F(1, 2)))
    right = subtract(subtract(add(deleted_value, force_gain), displacement_cost),
                     cubic_remainder)
    assert subtract(uncut_value, cut_value) == right
    assert all(cubic_remainder[i] == 0 for i in range(3))
    assert all(displacement_cost[i] == 0 for i in range(4))
    assert deleted_value[2] > 0 and force_gain[2] > 0
    assert any(cubic_remainder[3:])
    assert any(any(row[2:]) for row in completed_error)
    assert any(displacement_cost[4:])
    return {
        "plaquette_cut_coefficient": str(coefficient),
        "complete_common_center_hessian_entries": DIMENSION ** 2,
        "identity_checked_through_degree": ORDER,
        "deleted_scalar_quadratic_coefficient": str(deleted_value[2]),
        "force_square_quadratic_coefficient": str(force_gain[2]),
        "full_cubic_remainder_coefficients": [str(x) for x in cubic_remainder],
        "nonlinear_completed_square_coefficients": [str(x) for x in displacement_cost],
    }


def geometric_sum_checks():
    count = 0
    for q in (F(1, 2), F(2, 3), F(3, 4)):
        infinite_one_dimensional = (1 + q) / (1 - q)
        for period in range(1, 9):
            finite = sum((q ** min(j, period - j) for j in range(period)), F(0))
            assert finite <= infinite_one_dimensional
            assert 12 * finite ** 4 / 2 <= 6 * infinite_one_dimensional ** 4
            count += 1
    return count


def main():
    cases = []
    comparisons = []
    for seed in (5, 13, 29):
        direction = terminal_direction(seed)
        results = {}
        for coefficient in (F(1), F(1, 2), F(0)):
            result = stationary_case(coefficient, direction)
            results[coefficient] = result
            cases.append({"terminal_direction": [str(x) for x in direction],
                          **result[3]})
        for coefficient in (F(1, 2), F(0)):
            comparisons.append({"seed": seed, **cut_comparison(
                results[F(1)], results[coefficient], coefficient)})
    assert any(F(row["cubic_stationary_coefficient"]) for row in cases)
    certificate = {
        "scientific_input": INPUT,
        "human_operator": "Li Botao",
        "AI_author": "ChatGPT, GPT-6 Astra Pro, curved_scalar agent",
        "scope": "Exact finite jets of a complete 24-coordinate compact SU(2) "
                 "scalar example; not a verification of the grouped physical "
                 "81-path reference, uniform analytic proof, or milestone closure.",
        "arithmetic": "fractions.Fraction; no floating-point arithmetic",
        "exact_jet_degree": ORDER,
        "stationary_cases": cases,
        "common_center_cut_comparisons": comparisons,
        "rational_periodic_geometric_sum_cases": geometric_sum_checks(),
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "all_checks_passed": True,
    }
    output = HERE / "stationary_action_certificate.json"
    output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"all_checks_passed": True,
                      "full_coordinate_stationary_cases": len(cases),
                      "full_common_center_cut_comparisons": len(comparisons),
                      "exact_jet_degree": ORDER,
                      "geometric_sum_cases": certificate[
                          "rational_periodic_geometric_sum_cases"],
                      "certificate": str(output)}, indent=2))


if __name__ == "__main__":
    main()
