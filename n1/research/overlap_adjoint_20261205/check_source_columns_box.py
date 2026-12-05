"""Exact finite checks for source_columns_conditional_box.md.

The matrices retain four spin and three colour coordinates per site. They
test Majorana/Ginsparg--Wilson algebra and full determinant identities, not
the physical gauge probability or a realization by Wilson links.
"""
from fractions import Fraction
from itertools import combinations, product
from collections import Counter
import json

import sympy as sp


def pfaffian(matrix):
    """Exact pivoted skew elimination, without choosing a determinant root."""
    size = matrix.rows
    assert size == matrix.cols and size % 2 == 0
    assert matrix.T == -matrix
    data = [[Fraction(matrix[i, j]) for j in range(size)] for i in range(size)]
    value = Fraction(1)
    for k in range(0, size - 1, 2):
        pivot_index = next((j for j in range(k + 1, size) if data[k][j]), None)
        if pivot_index is None:
            return sp.Integer(0)
        if pivot_index != k + 1:
            data[k + 1], data[pivot_index] = data[pivot_index], data[k + 1]
            for row in data:
                row[k + 1], row[pivot_index] = row[pivot_index], row[k + 1]
            value = -value
        pivot = data[k][k + 1]
        value *= pivot
        for i in range(k + 2, size):
            for j in range(i + 1, size):
                data[i][j] += (
                    data[k + 1][i] * data[k][j]
                    - data[k][i] * data[k + 1][j]
                ) / pivot
                data[j][i] = -data[i][j]
    return sp.Rational(value.numerator, value.denominator)


def spin_matrices():
    # Literal fourth gamma, grading and spinJ from verify_overlap.py.
    gamma = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                       [1, 0, 0, 0], [0, 1, 0, 0]])
    grading = sp.diag(1, 1, -1, -1)
    spinj = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                       [0, 0, 0, 1], [0, 0, -1, 0]])
    return gamma, grading, spinj.inv() * grading


def full_dirac(internal_skew):
    gamma, _, _ = spin_matrices()
    size = internal_skew.rows
    inverse_square = (sp.eye(size) - internal_skew**2).inv()
    return (sp.kronecker_product(sp.eye(4), inverse_square)
            - sp.kronecker_product(gamma, internal_skew * inverse_square))


def active_skew():
    first = sp.Matrix([[0, 1, 0], [-1, 0, 2], [0, -2, 0]]) / 3
    second = sp.Matrix([[0, 0, 2], [0, 0, 1], [-2, -1, 0]]) / 5
    between = sp.diag(sp.Rational(2, 5), sp.Rational(3, 7), sp.Rational(1, 2))
    return first.row_join(between).col_join((-between).row_join(second))


def hs_squared(matrix):
    return sp.trace(matrix.T * matrix)


def matrix_checks():
    gamma, grading, charge = spin_matrices()
    internal = active_skew()
    original = full_dirac(internal)
    identity = sp.eye(24)
    chir = sp.kronecker_product(grading, sp.eye(6))
    c_fine = sp.kronecker_product(charge, sp.eye(6))
    inverse = identity + sp.kronecker_product(gamma, internal)
    assert original * inverse == identity
    assert original.T * c_fine == c_fine * original
    assert original.T == chir * original * chir
    assert original.T * original == (original + original.T) / 2
    hamiltonian = chir * (2 * original - identity)
    assert hamiltonian.T == hamiltonian
    assert hamiltonian**2 == identity
    original_pfaffian = pfaffian(c_fine * original) / pfaffian(c_fine)
    assert original_pfaffian > 0
    assert original_pfaffian**2 == original.det(method="domain-ge")
    mark = sp.kronecker_product(sp.eye(4), sp.eye(6)[:, :3])
    column_identities = 0
    determinant_identities = 0
    outgoing_types = {"regular": 0, "detected_zero": 0, "undetected_zero": 0}
    for a, d, denominator in ((3, 4, 5), (5, 12, 13)):
        rows = sp.kronecker_product(
            sp.eye(4), (a * sp.eye(3)).row_join(d * sp.eye(3)) / denominator
        )
        assert rows * rows.T == sp.eye(12)
        assert rows.T * rows * original != original * rows.T * rows
        source_columns = inverse * rows.T
        for b in (sp.Integer(3), sp.Integer(9)):
            contact = (1 - 1 / b) / 2
            strength = 1 / (b * contact)
            lifted = original + strength * rows.T * rows
            middle = sp.eye(12) + strength * rows * inverse * rows.T
            lifted_inverse = (inverse - strength * source_columns
                              * middle.inv() * rows * inverse)
            assert lifted_inverse * lifted == identity
            assert (middle + middle.T) / 2 == (1 + strength) * sp.eye(12)
            assert b * strength / (1 + strength) == 2 * b / (b + 1)
            lifted_pfaffian = pfaffian(c_fine * lifted) / pfaffian(c_fine)
            ratio = contact**6 * lifted_pfaffian / original_pfaffian
            assert ratio > 0
            assert ratio**2 == contact**12 * middle.det(method="domain-ge")
            for z in (sp.Integer(2), sp.Integer(3)):
                marked = chir * (z * identity - hamiltonian).inv() * mark
                # An explicit conservative A certified entirely by rational HS norms.
                source_square = hs_squared(source_columns) / b**2
                marked_square = hs_squared(inverse * marked)
                bound = 1 + source_square + marked_square
                assert source_square <= bound**2
                assert marked_square <= bound**2
                assert hs_squared(lifted_inverse * marked) <= (bound * (1 + 2 * bound))**2
                column_identities += 1

            visible = sp.eye(6)
            visible[0, 0] = 0
            invisible_vector = sp.Matrix([d, 0, 0, -a, 0, 0]) / denominator
            invisible = sp.eye(6) - invisible_vector * invisible_vector.T
            alternatives = (
                ("regular", full_dirac(2 * internal / 3)),
                ("detected_zero", sp.kronecker_product(sp.eye(4), visible)),
                ("undetected_zero", sp.kronecker_product(sp.eye(4), invisible)),
            )
            for kind, outgoing in alternatives:
                assert outgoing.T * c_fine == c_fine * outgoing
                assert outgoing.T * outgoing == (outgoing + outgoing.T) / 2
                outgoing_lift = outgoing + strength * rows.T * rows
                outgoing_pfaffian = pfaffian(c_fine * outgoing_lift) / pfaffian(c_fine)
                relative = identity + lifted_inverse * (outgoing - original)
                assert outgoing_lift == lifted * relative
                assert (outgoing_pfaffian / lifted_pfaffian)**2 == relative.det(method="domain-ge")
                if kind == "detected_zero":
                    assert outgoing.det() == 0 and outgoing_pfaffian > 0
                elif kind == "undetected_zero":
                    assert outgoing_pfaffian == 0
                    assert rows * sp.kronecker_product(sp.eye(4), invisible_vector) == sp.zeros(12, 4)
                else:
                    assert outgoing_pfaffian > 0
                outgoing_types[kind] += 1
                determinant_identities += 1
    return column_identities, determinant_identities, outgoing_types


def hidden_inverse_checks():
    gamma, grading, charge = spin_matrices()
    active = active_skew()
    rows_internal = (3 * sp.eye(3)).row_join(4 * sp.eye(3)).row_join(sp.zeros(3)) / 5
    rows = sp.kronecker_product(sp.eye(4), rows_internal)
    mark = sp.kronecker_product(sp.eye(4), sp.eye(9)[:, :6])
    c_fine = sp.kronecker_product(charge, sp.eye(9))
    chir = sp.kronecker_product(grading, sp.eye(9))
    reference_columns = None
    reference_marks = None
    reference_ratio = None
    checks = 0
    for value in (1, 10, 1000):
        hidden = sp.Matrix([[0, value, 0], [-value, 0, 0], [0, 0, 0]])
        internal = sp.diag(active, hidden)
        inverse = sp.eye(36) + sp.kronecker_product(gamma, internal)
        original = full_dirac(internal)
        hamiltonian = chir * (2 * original - sp.eye(36))
        columns = inverse * rows.T
        marked = inverse * chir * (2 * sp.eye(36) - hamiltonian).inv() * mark
        # The full inverse has a column of length sqrt(1+value^2).
        assert hs_squared(inverse[:, 6]) == 1 + value**2
        pf0 = pfaffian(c_fine * original) / pfaffian(c_fine)
        pf1 = pfaffian(c_fine * (original + rows.T * rows)) / pfaffian(c_fine)
        assert pf0 > 0 and pf1 > 0
        ratio = pf1 / pf0
        if reference_columns is not None:
            assert columns == reference_columns
            assert marked == reference_marks
            assert ratio == reference_ratio
        reference_columns, reference_marks, reference_ratio = columns, marked, ratio
        checks += 1
    return checks


def terminal_path(site, width):
    if width == 1:
        assert site == (0, 0, 0, 0)
        return [site]
    child = width // 3
    quotient = tuple(x // child for x in site)
    remainder = tuple(x % child for x in site)
    current = [0, 0, 0, 0]
    path = [tuple(current)]
    for axis in range(4):
        for _ in range(quotient[axis] * child):
            current[axis] += 1
            path.append(tuple(current))
    offset = tuple(current)
    path.extend(tuple(offset[k] + vertex[k] for k in range(4))
                for vertex in terminal_path(remainder, child)[1:])
    assert path[-1] == site
    return path


def edge_key(first, second):
    changed = [axis for axis in range(4) if first[axis] != second[axis]]
    assert len(changed) == 1
    axis = changed[0]
    assert abs(first[axis] - second[axis]) == 1
    return (min(first, second), axis)


def tree_checks():
    monotone_paths = 0
    boundary_paths = 0
    for b, widths, starts in (
        (3, (2,), (0, 2, 3)),
        (9, (2, 4), (0, 4, 8, 9)),
    ):
        tree = set()
        paths = {}
        for site in product(range(b), repeat=4):
            path = terminal_path(site, b)
            assert len(path) - 1 == sum(site)
            assert all(all(first[k] <= second[k] for k in range(4))
                       for first, second in zip(path, path[1:]))
            tree.update(edge_key(first, second) for first, second in zip(path, path[1:]))
            paths[site] = path
            monotone_paths += 1
        assert len(tree) == b**4 - 1
        for width, lower in product(widths, product(starts, repeat=4)):
            upper = tuple(x + width for x in lower)
            for offset in product(range(width + 1), repeat=4):
                site = tuple(lower[k] + offset[k] for k in range(4))
                root = tuple((x // b) * b for x in site)
                relative = tuple(site[k] - root[k] for k in range(4))
                full = [tuple(root[k] + point[k] for k in range(4))
                        for point in paths[relative]]
                found = []
                for point in reversed(full):
                    found.append(point)
                    if any(point[k] in (lower[k], upper[k]) for k in range(4)):
                        break
                else:
                    current = list(root)
                    while current[0] < upper[0]:
                        current[0] += 1
                        found.append(tuple(current))
                assert len(found) - 1 <= 5 * width
                assert all(all(lower[k] <= point[k] <= upper[k] for k in range(4))
                           for point in found)
                assert any(found[-1][k] in (lower[k], upper[k]) for k in range(4))
                for first, second in zip(found, found[1:]):
                    local_first = tuple(first[k] - root[k] for k in range(4))
                    local_second = tuple(second[k] - root[k] for k in range(4))
                    assert edge_key(local_first, local_second) in tree
                boundary_paths += 1
    assert 152**2 * 2 < 216**2
    return monotone_paths, boundary_paths


def translated_box_faces():
    cases = 0
    for period, width in ((4, 1), (4, 2), (6, 2)):
        counts = Counter()
        for corner in product(range(period), repeat=4):
            for first, second in combinations(range(4), 2):
                ranges = [range(width if axis in (first, second) else width + 1)
                          for axis in range(4)]
                for offset in product(*ranges):
                    base = tuple((corner[axis] + offset[axis]) % period
                                 for axis in range(4))
                    counts[(base, first, second)] += 1
        assert len(counts) == 6 * period**4
        assert set(counts.values()) == {width**2 * (width + 1)**2}
        cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    columns, determinants, outgoing = matrix_checks()
    hidden = hidden_inverse_checks()
    monotone, boundary = tree_checks()
    face_counts = translated_box_faces()
    print(json.dumps({
        "exact_marked_column_cases": columns,
        "full_Pfaffian_relative_determinant_cases": determinants,
        "outgoing_cases": outgoing,
        "full_inverse_divergence_controls": hidden,
        "complete_monotone_terminal_paths": monotone,
        "frozen_paths_to_box_boundary": boundary,
        "exact_periodic_box_face_multiplicity_cases": face_counts,
        "physical_gauge_integral_evaluated": False,
    }, indent=2))
