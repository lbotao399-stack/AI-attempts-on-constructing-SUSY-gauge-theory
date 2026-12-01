"""Exact native-original S4/axial classification of the local cubic gluino.

Issue 23; input main e8387786d2f736d44f940021a288f96c44c7aaa2.
The gamma matrices, C, n and fundamental Pauli trace are unchanged from
n1/supercurrent_channels.py.  Commuting variables only encode a symmetric
spin tensor; the physical nonzero control uses all 12 Grassmann variables.
"""

from collections import Counter, deque
from itertools import combinations_with_replacement, permutations, product

from sympy import (
    I,
    Matrix,
    Poly,
    Rational,
    conjugate,
    expand,
    eye,
    kronecker_product,
    simplify,
    sqrt,
    symbols,
    zeros,
)
from sympy.physics.matrices import msigma


def clifford_data():
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    charge = gamma[1] * gamma[3]
    gamma_n = sum(gamma, zeros(4))
    return gamma, gamma5, charge, gamma_n


def same_matrix(left, right):
    assert left.shape == right.shape
    assert (left - right).applyfunc(expand) == zeros(*left.shape)


def polynomial_coordinates():
    variables = symbols("x1:5")
    triples = tuple(combinations_with_replacement(range(4), 3))
    powers = tuple(tuple(t.count(j) for j in range(4)) for t in triples)
    return variables, triples, powers


def symmetric_cube(matrix):
    variables, triples, powers = polynomial_coordinates()
    image = matrix * Matrix(variables)
    return Matrix(
        [
            [
                Poly(expand(image[i] * image[j] * image[k]), *variables).coeff_monomial(power)
                for power in powers
            ]
            for i, j, k in triples
        ]
    )


def cubic_polynomial_matrix(output):
    variables, _, powers = polynomial_coordinates()
    return Matrix(
        [
            [Poly(expand(component), *variables).coeff_monomial(power) for power in powers]
            for component in output
        ]
    )


def cycle_type(permutation):
    visited, lengths = set(), []
    for start in range(4):
        if start in visited:
            continue
        current, length = start, 0
        while current not in visited:
            visited.add(current)
            current = permutation[current]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def permutation_lifts():
    gamma, gamma5, charge, gamma_n = clifford_data()
    generators = [
        (I * gamma5 * (gamma[j] - gamma[j + 1]) / sqrt(2)).applyfunc(expand)
        for j in range(3)
    ]
    for j, lift in enumerate(generators):
        same_matrix(lift * lift, eye(4))
        same_matrix(lift.T * charge * lift, charge)
        same_matrix(lift.H * lift, eye(4))
        same_matrix(lift * gamma_n, gamma_n * lift)
        for axis in range(4):
            image = j + 1 if axis == j else j if axis == j + 1 else axis
            same_matrix(lift * gamma[axis] * lift, gamma[image])
    for j in (0, 1):
        same_matrix(
            generators[j] * generators[j + 1] * generators[j],
            generators[j + 1] * generators[j] * generators[j + 1],
        )
    same_matrix(generators[0] * generators[2], -generators[2] * generators[0])
    # The factor i is necessary for the preserved Majorana charge pairing.
    wrong = gamma5 * (gamma[0] - gamma[1]) / sqrt(2)
    same_matrix(wrong.T * charge * wrong, -charge)
    assert (wrong.T * charge * wrong).applyfunc(expand) != charge

    identity = tuple(range(4))
    found = {identity: eye(4)}
    queue = deque([identity])
    while queue:
        permutation = queue.popleft()
        for j, lift in enumerate(generators):
            new = tuple(j + 1 if x == j else j if x == j + 1 else x for x in permutation)
            candidate = (lift * found[permutation]).applyfunc(expand)
            if new not in found:
                found[new] = candidate
                queue.append(new)
            else:
                residual = (candidate - found[new]).applyfunc(expand)
                opposite = (candidate + found[new]).applyfunc(expand)
                assert residual == zeros(4) or opposite == zeros(4)
    assert len(found) == 24
    return generators, found


def check_characters_and_axial():
    gamma, gamma5, charge, gamma_n = clifford_data()
    _, lifts = permutation_lifts()
    class_sizes = Counter()
    class_summands = {}
    for permutation, lift in lifts.items():
        kind = cycle_type(permutation)
        character = expand(lift.trace())
        character_squared_element = expand((lift * lift).trace())
        character_cubed_element = expand((lift * lift * lift).trace())
        symmetric_character = expand(
            (character**3 + 3 * character * character_squared_element + 2 * character_cubed_element) / 6
        )
        summand = simplify(conjugate(character) * symmetric_character)
        class_sizes[kind] += 1
        assert kind not in class_summands or class_summands[kind] == summand
        class_summands[kind] = summand
    assert class_sizes == {
        (1, 1, 1, 1): 1,
        (2, 1, 1): 6,
        (2, 2): 3,
        (3, 1): 8,
        (4,): 6,
    }
    assert class_summands == {
        (1, 1, 1, 1): 80,
        (2, 1, 1): 0,
        (2, 2): 0,
        (3, 1): -4,
        (4,): 0,
    }
    assert sum(class_sizes[k] * class_summands[k] for k in class_sizes) == 48

    # Clear sqrt(2) without altering the lift: degree three contributes an
    # additional factor 2, so M Sym^3(N) = 2 N M for N = sqrt(2) U.
    constraints = []
    for j in range(3):
        numerator = (I * gamma5 * (gamma[j] - gamma[j + 1])).applyfunc(expand)
        constraints.append(
            kronecker_product(eye(4), symmetric_cube(numerator).T)
            - 2 * kronecker_product(numerator, eye(20))
        )
    coordinate_constraints = Matrix.vstack(*constraints)
    assert coordinate_constraints.rank() == 78
    axial_constraints = (
        kronecker_product(eye(4), symmetric_cube(gamma5).T)
        - kronecker_product(gamma5, eye(20))
    )
    full_constraints = Matrix.vstack(coordinate_constraints, axial_constraints)
    assert full_constraints.rank() == 79

    variables, _, _ = polynomial_coordinates()
    column = Matrix(variables)
    scalar = (column.T * charge * gamma_n * column)[0]
    wrong_axial = cubic_polynomial_matrix(scalar * column)
    allowed = cubic_polynomial_matrix(scalar * gamma_n * column)
    assert Matrix.hstack(Matrix(list(wrong_axial)), Matrix(list(allowed))).rank() == 2
    for candidate in (wrong_axial, allowed):
        same_matrix(coordinate_constraints * Matrix(list(candidate)), zeros(240, 1))
    same_matrix(full_constraints * Matrix(list(allowed)), zeros(320, 1))
    same_matrix(wrong_axial * symmetric_cube(I * gamma5), I * gamma5 * wrong_axial)
    same_matrix(allowed * symmetric_cube(I * gamma5), -I * gamma5 * allowed)
    assert axial_constraints * Matrix(list(wrong_axial)) != zeros(80, 1)
    same_matrix(allowed * symmetric_cube(-eye(4)), -allowed)

    # This proper double-axis reversal belongs to the repaired symmetry group,
    # but not to the original based-plaquette action. Imposing it loses the cubic.
    inadmissible_extra_lift = gamma[0] * gamma[1]
    extra = (
        kronecker_product(eye(4), symmetric_cube(inadmissible_extra_lift).T)
        - kronecker_product(inadmissible_extra_lift, eye(20))
    )
    assert Matrix.vstack(full_constraints, extra).rank() == 80
    assert extra * Matrix(list(allowed)) != zeros(80, 1)
    print("S4 class sum (80 + 8*(-4))/24 = 2; exact intertwiner rank 78 of 80.")
    print("Axial divergence character leaves rank 79: exactly one nonzero cubic channel.")
    print("Adding the invalid proper double reversal gives rank 80 and incorrectly deletes it.")
    return allowed


def add_grassmann(target, indices, value):
    if not value or len(set(indices)) != len(indices):
        return
    inversions = sum(indices[i] > indices[j] for i in range(len(indices)) for j in range(i + 1, len(indices)))
    key = tuple(sorted(indices))
    target[key] = expand(target.get(key, 0) + (-1) ** inversions * value)
    if target[key] == 0:
        del target[key]


def epsilon(first, second, third):
    if len({first, second, third}) != 3:
        return 0
    indices = (first, second, third)
    return (-1) ** sum(indices[i] > indices[j] for i in range(3) for j in range(i + 1, 3))


def trace_cubic(bilinear, output_matrix):
    """tr[(lambda^T bilinear lambda) output_matrix lambda], with original Ta."""
    result = [dict() for _ in range(4)]
    for a, b, c in permutations(range(3)):
        color = -Rational(epsilon(a, b, c), 4)
        for alpha, beta, spin, rho in product(range(4), repeat=4):
            add_grassmann(
                result[rho],
                (4 * a + alpha, 4 * b + beta, 4 * c + spin),
                color * bilinear[alpha, beta] * output_matrix[rho, spin],
            )
    return result


def sum_grassmann(columns):
    result = [dict() for _ in range(4)]
    for column in columns:
        for rho, entries in enumerate(column):
            for indices, value in entries.items():
                add_grassmann(result[rho], indices, value)
    return result


def check_color_grassmann_and_eom():
    gamma, gamma5, charge, gamma_n = clifford_data()
    generators = [-I * msigma(j) / 2 for j in (1, 2, 3)]
    for a, b in product(range(3), repeat=2):
        assert (generators[a] * generators[b]).trace() == -Rational(int(a == b), 2)
        same_matrix(
            generators[a] * generators[b] - generators[b] * generators[a],
            sum((epsilon(a, b, c) * generators[c] for c in range(3)), zeros(2)),
        )
    for a, b, c in product(range(3), repeat=3):
        assert (generators[a] * generators[b] * generators[c]).trace() == -Rational(epsilon(a, b, c), 4)
    same_matrix((charge * gamma_n).T, charge * gamma_n)
    same_matrix(gamma_n * gamma_n, 4 * eye(4))

    cubic = trace_cubic(charge * gamma_n, gamma_n)
    assert any(cubic)
    # Word lambda^1_1 lambda^2_1 lambda^3_3, in exactly that color/spin order.
    word = (0, 4, 10)
    assert [component.get(word, 0) for component in cubic] == [0, 0, 2, 2 * I]
    isotropic = sum_grassmann([trace_cubic(charge * g, g) for g in gamma])
    assert isotropic == [dict(), dict(), dict(), dict()]

    # j^d_nu = delta S_f/delta A^d_nu
    #        = (1/2) epsilon_(a d b) lambda^{aT} C gamma_nu lambda^b.
    # Here evaluate tr[gamma(n) lambda n_nu j_nu] directly in its original order.
    force_contraction = [dict() for _ in range(4)]
    for d, a, b in product(range(3), repeat=3):
        color = -Rational(epsilon(a, d, b), 4)
        for spin, alpha, beta, rho in product(range(4), repeat=4):
            add_grassmann(
                force_contraction[rho],
                (4 * d + spin, 4 * a + alpha, 4 * b + beta),
                color * gamma_n[rho, spin] * (charge * gamma_n)[alpha, beta],
            )
    assert force_contraction == [
        {indices: -value for indices, value in component.items()} for component in cubic
    ]
    print("Physical trace/Grassmann control: word lambda^1_1 lambda^2_1 lambda^3_3 has outputs (0,0,2,2i).")
    print("Isotropic cubic vanishes by exact Fierz identity; anisotropic contraction is nonzero.")
    print("Fermion-force contraction equals minus the displayed cubic; gauge EOM has DF + g^2*cubic = 0.")


def main():
    check_characters_and_axial()
    check_color_grassmann_and_eom()
    print("PASS: full native S4, axial character, complete cubic tensor, physical trace and nonlinear EOM sign.")


if __name__ == "__main__":
    main()
