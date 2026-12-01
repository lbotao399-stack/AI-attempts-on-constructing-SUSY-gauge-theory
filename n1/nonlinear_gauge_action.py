"""Exact checks for the nonlinear gauge completion of the blocked Hessian.

The exterior-square identity is checked with all matrix entries independent.
The cubic BRST calculation uses a free associative algebra, so it imposes no
SU(2)-specific trace identities or color normalization. Analytic locality and
the matrix-logarithm existence theorem are proved in nonlinear_gauge_action.md;
these finite checks do not replace those arguments.
"""

from fractions import Fraction
from itertools import combinations, product

import sympy as sp


PLANES = tuple(combinations(range(4), 2))


def exterior_square(matrix):
    return sp.Matrix([
        [matrix[i, k] * matrix[j, l] - matrix[i, l] * matrix[j, k]
         for k, l in PLANES]
        for i, j in PLANES
    ])


def plaquette_matrix(momentum):
    return sp.Matrix([
        [momentum[i] * int(j == a) - momentum[j] * int(i == a)
         for a in range(4)]
        for i, j in PLANES
    ])


def check_exterior_factorization():
    # No symmetry, reality, or positivity restriction is imposed here.
    inverse_covariance = sp.Matrix(4, 4, sp.symbols("h0:16"))
    left = sp.Matrix(sp.symbols("u0:4"))
    right = sp.Matrix(sp.symbols("v0:4"))
    denominator = (left.T * inverse_covariance * right)[0]
    numerator = (
        denominator * inverse_covariance
        - inverse_covariance * right * left.T * inverse_covariance
    )
    curvature = (
        plaquette_matrix(left).T
        * exterior_square(inverse_covariance)
        * plaquette_matrix(right)
    )
    assert all(sp.expand(entry) == 0 for entry in curvature - numerator)
    assert all(sp.expand(entry) == 0 for entry in numerator * right)
    assert all(sp.expand(entry) == 0 for entry in left.T * numerator)

    scalar = sp.symbols("r")
    assert all(sp.expand(entry) == 0 for entry in (
        exterior_square(scalar * inverse_covariance)
        - scalar**2 * exterior_square(inverse_covariance)
    ))

    # A dense positive example checks the real-momentum interpretation and
    # the ordering of the six independently oriented plaquette components.
    triangular = sp.Matrix([[1, 1, 0, 1], [0, 2, 1, 0],
                            [0, 0, 1, 1], [0, 0, 0, 3]])
    inverse_covariance = triangular.T * triangular
    q = sp.Matrix([sp.I - 1, -sp.I - 1, -2, 0])
    denominator = (q.conjugate().T * inverse_covariance * q)[0]
    kernel = exterior_square(inverse_covariance) / denominator
    assert all(sp.simplify(kernel[:n, :n].det()) > 0 for n in range(1, 7))
    hessian = (
        inverse_covariance
        - inverse_covariance * q * q.conjugate().T * inverse_covariance / denominator
    )
    assert hessian.rank() == 3
    assert sp.simplify(hessian * q) == sp.zeros(4, 1)
    assert sp.simplify(
        plaquette_matrix(q).conjugate().T * kernel * plaquette_matrix(q) - hessian
    ) == sp.zeros(4)


class NC:
    """Finite rational linear combinations of noncommutative words."""

    def __init__(self, terms=None):
        self.terms = {
            tuple(word): Fraction(coefficient)
            for word, coefficient in (terms or {}).items() if coefficient
        }

    @staticmethod
    def letter(name):
        return NC({(name,): Fraction(1)})

    def __add__(self, other):
        answer = dict(self.terms)
        for word, coefficient in other.terms.items():
            answer[word] = answer.get(word, Fraction(0)) + coefficient
        return NC(answer)

    def __neg__(self):
        return self.scaled(-1)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        answer = {}
        for left, left_coefficient in self.terms.items():
            for right, right_coefficient in other.terms.items():
                word = left + right
                answer[word] = answer.get(word, Fraction(0)) + left_coefficient * right_coefficient
        return NC(answer)

    def scaled(self, coefficient):
        return NC({word: coefficient * value for word, value in self.terms.items()})

    def varied(self, replacements):
        answer = NC()
        for word, coefficient in self.terms.items():
            for index, letter in enumerate(word):
                for replacement, value in replacements.get(letter, NC()).terms.items():
                    changed = word[:index] + replacement + word[index + 1:]
                    answer = answer + NC({changed: coefficient * value})
        return answer

    def trace_words(self):
        # Every expression tested has at most one ghost. Rotating it past
        # the remaining, even letters therefore introduces no graded sign.
        answer = {}
        for word, coefficient in self.terms.items():
            canonical = min(word[n:] + word[:n] for n in range(len(word))) if word else ()
            answer[canonical] = answer.get(canonical, Fraction(0)) + coefficient
        return NC(answer)

    def __eq__(self, other):
        return self.terms == other.terms


def nc_sum(expressions):
    answer = NC()
    for expression in expressions:
        answer = answer + expression
    return answer


def bracket(left, right):
    return left * right - right * left


def plaquette_and_path(prefix, root):
    fields = [NC.letter(f"{prefix}A{j}") for j in range(4)]
    ghosts = [NC.letter(f"{prefix}c{j}") for j in range(4)]
    a, b, c, d = fields
    oriented = [a, b, -c, -d]
    first = nc_sum(oriented)
    second = nc_sum(bracket(oriented[i], oriented[j])
                    for i, j in combinations(range(4), 2)).scaled(Fraction(1, 2))

    # Independent multiplication of the four exponential Taylor series,
    # followed by log(1+z)=z-z^2/2, through homogeneous degree two.
    product_second = (
        nc_sum(entry * entry for entry in oriented).scaled(Fraction(1, 2))
        + nc_sum(oriented[i] * oriented[j] for i, j in combinations(range(4), 2))
    )
    assert product_second - (first * first).scaled(Fraction(1, 2)) == second

    # U^g_xy = g_x^{-1} U_xy g_y, exactly the repository's convention.
    endpoints = [(0, 1), (1, 2), (3, 2), (0, 3)]
    s0 = {}
    s1 = {}
    for j, (source, target) in enumerate(endpoints):
        s0[f"{prefix}A{j}"] = ghosts[target] - ghosts[source]
        s1[f"{prefix}A{j}"] = bracket(fields[j], ghosts[source] + ghosts[target]).scaled(Fraction(1, 2))
    assert first.varied(s0) == NC()
    assert second.varied(s0) + first.varied(s1) + bracket(ghosts[0], first) == NC()

    # A three-link transport path from the common output site to this
    # plaquette's base site. Its interior gauge parameters cancel exactly.
    path_fields = [NC.letter(f"{prefix}L{j}") for j in range(3)]
    interior = [NC.letter(f"{prefix}b{j}") for j in range(2)]
    path_ghosts = [root, *interior, ghosts[0]]
    for j in range(3):
        s0[f"{prefix}L{j}"] = path_ghosts[j + 1] - path_ghosts[j]
    path = nc_sum(path_fields)
    assert path.varied(s0) == ghosts[0] - root
    transported_second = second + bracket(path, first)
    assert (
        transported_second.varied(s0) + first.varied(s1) + bracket(root, first)
    ) == NC()

    # Negative controls distinguish endpoint transport and the BCH sign.
    assert second.varied(s0) + first.varied(s1) + bracket(root, first) != NC()
    wrong_second = -second + bracket(path, first)
    assert wrong_second.varied(s0) + first.varied(s1) + bracket(root, first) != NC()
    wrong_s1 = {name: -value for name, value in s1.items()}
    assert transported_second.varied(s0) + first.varied(wrong_s1) + bracket(root, first) != NC()
    return first, transported_second, s0, s1


def check_cubic_brst():
    root = NC.letter("root_ghost")
    first_data = plaquette_and_path("p", root)
    second_data = plaquette_and_path("q", root)
    s0 = {**first_data[2], **second_data[2]}
    s1 = {**first_data[3], **second_data[3]}

    # Two output components with dense real mixing of distinct input
    # plaquettes. This tests the full cubic trace, not just a single curl.
    z1 = [first_data[0].scaled(2) + second_data[0],
          -first_data[0] + second_data[0].scaled(3)]
    z2 = [first_data[1].scaled(2) + second_data[1],
          -first_data[1] + second_data[1].scaled(3)]
    quadratic = nc_sum(entry * entry for entry in z1).scaled(Fraction(1, 2))
    cubic = nc_sum(left * right for left, right in zip(z1, z2))
    assert quadratic.varied(s0) == NC()
    assert (cubic.varied(s0) + quadratic.varied(s1)).trace_words() == NC()
    # Reversing the BRST correction must be detected at action level too.
    assert (cubic.varied(s0) - quadratic.varied(s1)).trace_words() != NC()


def coordinate_path(displacement):
    return [axis + 1 if value > 0 else -(axis + 1)
            for axis, value in enumerate(displacement)
            for _ in range(abs(value))]


def check_path_area():
    checked = 0
    for first, second in product(tuple(product((-1, 0, 1), repeat=4)), repeat=2):
        word = coordinate_path(first) + coordinate_path(second)
        swaps = 0
        # Stable ordering exchanges only perpendicular neighboring steps;
        # each exchange is one translated, possibly reversed plaquette.
        for end in range(len(word), 0, -1):
            for index in range(end - 1):
                if abs(word[index]) > abs(word[index + 1]):
                    word[index], word[index + 1] = word[index + 1], word[index]
                    swaps += 1
        expected = sum(abs(first[mu] * second[nu])
                       for mu in range(4) for nu in range(mu))
        assert swaps == expected
        reduced = []
        for step in word:
            if reduced and reduced[-1] == -step:
                reduced.pop()
            else:
                reduced.append(step)
        assert reduced == coordinate_path(tuple(a + b for a, b in zip(first, second)))
        checked += 1
    return checked


if __name__ == "__main__":
    check_exterior_factorization()
    check_cubic_brst()
    path_pairs = check_path_area()
    print("Universal exterior-square factorization and a dense positive gauge kernel passed.")
    print("Free-associative BCH, transported curvature, and cubic BRST identity passed.")
    print("Omitted transport, reversed BCH, and reversed BRST signs were detected.")
    print(f"Coordinate-path plaquette area verified for {path_pairs} signed displacement pairs.")
