"""Exact finite replay of the complete spatial scalar-kernel source theorem.

This is an auxiliary six-mode algebra with all 64 occupation states and
twelve Grassmann generators. It is not a replacement Wilson gauge measure.
Three noncommuting positive kernels have rank two each; their sum has rank
six. Both source-coefficient constructions retain all 27 grouped degrees.
"""

from hashlib import sha1, sha256
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp


def masks_of_degree(modes, degree):
    return [mask for mask in range(1 << modes) if mask.bit_count() == degree]


def selected(mask, modes):
    return [index for index in range(modes) if mask & (1 << index)]


def annihilators(modes):
    result = []
    for index in range(modes):
        entries = {}
        for mask in range(1 << modes):
            if mask & (1 << index):
                entries[mask ^ (1 << index), mask] = (-1) ** (
                    (mask & ((1 << index) - 1)).bit_count())
        result.append(sp.MutableSparseMatrix(1 << modes, 1 << modes, entries))
    return result


def exterior_complement_density(matrix):
    """det(B) Gamma(B^-1), constructed with complementary minors only."""
    modes = matrix.rows
    entries = {}
    for degree in range(modes + 1):
        for first in masks_of_degree(modes, degree):
            rows = selected(first, modes)
            row_complement = [i for i in range(modes) if i not in rows]
            for second in masks_of_degree(modes, degree):
                columns = selected(second, modes)
                column_complement = [i for i in range(modes) if i not in columns]
                value = (-1) ** (sum(rows) + sum(columns)) * matrix.extract(
                    column_complement, row_complement).det()
                if value:
                    entries[first, second] = value
    return sp.MutableSparseMatrix(1 << modes, 1 << modes, entries)


def assert_zero(matrix):
    assert all(sp.expand(value) == 0 for value in matrix), "nonzero matrix residual"


def assert_positive_semidefinite(matrix):
    """Exact symmetric elimination; zero pivots must have a zero whole row."""
    assert matrix == matrix.T
    current = sp.MutableDenseMatrix(matrix)
    positive = zero = 0
    for pivot in range(current.rows):
        value = current[pivot, pivot]
        assert value >= 0, (pivot, value)
        if value == 0:
            assert all(current[pivot, column] == 0
                       for column in range(pivot, current.cols))
            zero += 1
            continue
        positive += 1
        for row in range(pivot + 1, current.rows):
            for column in range(row, current.cols):
                entry = current[row, column] - (
                    current[row, pivot] * current[pivot, column] / value)
                current[row, column] = current[column, row] = entry
    return positive, zero


def assert_degree_blocks_positive(matrix, modes):
    positive = zero = 0
    for degree in range(modes + 1):
        masks = masks_of_degree(modes, degree)
        counts = assert_positive_semidefinite(matrix.extract(masks, masks))
        positive += counts[0]
        zero += counts[1]
    return positive, zero


def kernel_matrix(profiles, values):
    return sum((value * profile * profile.T
                for value, profile in zip(values, profiles)), sp.zeros(3))


def rational_string(value):
    return str(sp.cancel(value))


def run():
    modes = 6
    size = 1 << modes
    identity = sp.eye(size)
    c = annihilators(modes)
    for first in range(modes):
        for second in range(modes):
            assert_zero(c[first] * c[second] + c[second] * c[first])
            assert_zero(c[first] * c[second].T + c[second].T * c[first]
                        - int(first == second) * identity)

    spatial = sp.Matrix([[4, 1, 0], [1, 3, 1], [0, 1, 4]])
    assert_positive_semidefinite(spatial - sp.eye(3))
    matrix = sp.diag(spatial, spatial)
    matrix_inverse = matrix.inv()
    profiles = [sp.Matrix([1, 1, 0]), sp.Matrix([0, 1, 1]),
                sp.Matrix([1, 0, 2])]
    kernels = [sp.diag(profile * profile.T, profile * profile.T)
               for profile in profiles]
    assert all(kernel.rank() == 2 for kernel in kernels)
    assert sum(kernels, sp.zeros(modes)).rank() == modes
    assert all(kernels[first] * kernels[second] != kernels[second] * kernels[first]
               for first, second in combinations(range(3), 2))
    assert all(matrix * kernel != kernel * matrix for kernel in kernels)

    single_block = exterior_complement_density(spatial)
    density_without_pairing = sp.MutableSparseMatrix(
        sp.kronecker_product(single_block, single_block))
    # Independent complementary-minor construction on all six modes.
    assert_zero(density_without_pairing - exterior_complement_density(matrix))

    columns = []
    for profile in profiles:
        columns.append(sp.Matrix.vstack(profile, sp.zeros(3, 1)))
        columns.append(sp.Matrix.vstack(sp.zeros(3, 1), profile))
    column_matrix = sp.Matrix.hstack(*columns)
    gram = column_matrix.T * matrix_inverse * column_matrix
    flat_gram = column_matrix.T * column_matrix
    source_annihilators = [sum((column[index] * c[index]
                               for index in range(modes)), sp.zeros(size))
                           for column in columns]

    pair_exponential = sp.MutableSparseMatrix(identity)
    for first, second, coefficient in [
            (0, 4, sp.I / 3), (1, 5, sp.Rational(1, 2)),
            (2, 3, sp.Rational(1, 5))]:
        pair_exponential = pair_exponential * (
            identity - coefficient * c[first] * c[second])
    assert pair_exponential != pair_exponential.H
    assert pair_exponential.det() == 1
    assert all(source * pair_exponential == pair_exponential * source
               for source in source_annihilators)
    density = (pair_exponential * density_without_pairing * pair_exponential.H).applyfunc(sp.expand)
    assert_zero(density - density.H)

    coefficients = {}
    gram_coefficients = {}
    flat_coefficients = {}
    source_products = {0: sp.MutableSparseMatrix(identity)}
    subset_gram_checks = 0
    for mask in range(1 << modes):
        indices = selected(mask, modes)
        if mask:
            last = indices[-1]
            source_products[mask] = source_products[mask ^ (1 << last)] * (
                source_annihilators[last])
        word = source_products[mask]
        key = tuple(sum(index // 2 == source for index in indices)
                    for source in range(3))
        coefficient = word * density_without_pairing * word.T
        coefficients[key] = coefficients.get(key, sp.zeros(size)) + coefficient
        actual_gram = gram.extract(indices, indices).det()
        upper_gram = flat_gram.extract(indices, indices).det()
        assert 0 <= actual_gram <= upper_gram
        gram_coefficients[key] = gram_coefficients.get(key, 0) + actual_gram
        flat_coefficients[key] = flat_coefficients.get(key, 0) + upper_gram
        subset_gram_checks += 1
    assert set(coefficients) == set(product(range(3), repeat=3))

    zeta = sp.symbols('zeta0:3')
    changed_spatial = spatial + kernel_matrix(profiles, zeta)
    determinant = sp.Poly(sp.expand(changed_spatial.det() ** 2 / spatial.det() ** 2),
                          *zeta)
    flat_determinant = sp.Poly(sp.expand((sp.eye(3) + kernel_matrix(profiles, zeta)).det() ** 2),
                               *zeta)
    positive_pivots = zero_pivots = budget_positive_pivots = budget_zero_pivots = 0
    for key, coefficient in coefficients.items():
        assert determinant.coeff_monomial(key) == gram_coefficients[key]
        assert flat_determinant.coeff_monomial(key) == flat_coefficients[key]
        assert 0 <= gram_coefficients[key] <= flat_coefficients[key]
        exponential_coefficient = sp.prod(
            sp.trace(kernels[index]) ** key[index] / sp.factorial(key[index])
            for index in range(3))
        assert flat_coefficients[key] <= exponential_coefficient
        counts = assert_degree_blocks_positive(coefficient, modes)
        positive_pivots += counts[0]
        zero_pivots += counts[1]
        counts = assert_degree_blocks_positive(
            gram_coefficients[key] * density_without_pairing - coefficient, modes)
        budget_positive_pivots += counts[0]
        budget_zero_pivots += counts[1]
        assert coefficient[0, 0] == gram_coefficients[key] * density_without_pairing[0, 0]

    # An independent grid of actual shifted densities determines every
    # coefficient: degree in each tag is at most two, so 3^3 values suffice.
    interpolation_checks = 0
    for values in product(range(3), repeat=3):
        actual_block = exterior_complement_density(
            spatial + kernel_matrix(profiles, values))
        actual = sp.kronecker_product(actual_block, actual_block)
        expected = sum((sp.prod(values[index] ** key[index] for index in range(3))
                        * coefficient for key, coefficient in coefficients.items()),
                       sp.zeros(size))
        assert_zero(actual - expected)
        interpolation_checks += 1

    # Nonreal pairing and same-time original contacts are retained in the
    # original source map. The top scalar degree times an additional original
    # annihilation row must vanish, by saturation, rather than be multiplied
    # as a product of separately normalized insertion operators.
    pairing_source_checks = 0
    for key, coefficient in coefficients.items():
        paired = (pair_exponential * coefficient * pair_exponential.H).applyfunc(sp.expand)
        direct = sp.zeros(size)
        for mask, word in source_products.items():
            indices = selected(mask, modes)
            if key == tuple(sum(index // 2 == source for index in indices)
                            for source in range(3)):
                direct += word * density * word.H
        assert_zero(paired - direct)
        pairing_source_checks += 1
    saturated = pair_exponential * coefficients[(2, 2, 2)] * pair_exponential.H
    assert saturated.rank() == 1 and saturated[0, 0] > 0
    for operator in c:
        assert_zero(operator * saturated)
        assert_zero(saturated * operator.H)

    # Exact trace words on the whole 64-dimensional space. These are finite
    # controls of the Hölder budget, not physical gauge ensembles.
    word_keys = [((1, 0, 0), (0, 1, 0), (0, 0, 1)),
                 ((2, 0, 0), (0, 2, 0), (0, 0, 2)),
                 ((1, 1, 0), (0, 1, 1), (1, 0, 1))]
    paired_coefficients = {key: (pair_exponential * coefficients[key] * pair_exponential.H).applyfunc(sp.expand)
                           for key in {entry for word in word_keys for entry in word}}
    assert any(paired_coefficients[first] * paired_coefficients[second]
               != paired_coefficients[second] * paired_coefficients[first]
               for first, second in combinations(paired_coefficients, 2))
    denominator = sp.expand(sp.trace(
        (density * density).applyfunc(sp.expand) * density))
    trace_records = []
    for word in word_keys:
        numerator = sp.expand(sp.trace(
            (paired_coefficients[word[0]] * paired_coefficients[word[1]]).applyfunc(sp.expand)
            * paired_coefficients[word[2]]))
        bound = sp.prod(gram_coefficients[key] for key in word) * denominator
        assert sp.expand(numerator * sp.conjugate(numerator)) <= bound ** 2
        trace_records.append({
            'degrees': [list(key) for key in word],
            'numerator': str(sp.expand(numerator)),
            'denominator': rational_string(denominator),
            'normalized_bound': rational_string(bound / denominator),
        })

    # Gauge-dependent common conjugations: a rational orthogonal spatial
    # frame preserves every mixed determinant coefficient.
    frame = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5), 0],
                       [sp.Rational(4, 5), sp.Rational(3, 5), 0], [0, 0, 1]])
    assert frame.T * frame == sp.eye(3)
    conjugated = sp.eye(3) + frame * kernel_matrix(profiles, zeta) * frame.T
    assert sp.Poly(sp.expand(conjugated.det() ** 2), *zeta) == flat_determinant

    spacing, mass, radius, squared_profile_sum = sp.symbols('a m r squared_sum', positive=True)
    assert sp.expand(spacing ** 7 * spacing ** -3 - spacing ** 4) == 0
    assert sp.expand(spacing ** 4 - spacing * spacing ** 3) == 0
    assert sp.expand(6 * spacing - 6 * spacing ** -3 * spacing ** 4) == 0
    single_profile = sp.Poly((1 + radius * spacing ** 4 * squared_profile_sum / (1 + mass)) ** 6,
                            radius)
    for degree in range(7):
        assert sp.simplify(single_profile.coeff_monomial((degree,))
                           - sp.binomial(6, degree)
                           * (spacing ** 4 * squared_profile_sum / (1 + mass)) ** degree) == 0

    return {
        'scope': 'exact auxiliary full six-mode algebra; not a Wilson gauge ensemble',
        'arithmetic': 'SymPy exact rational and Gaussian-rational matrices',
        'coherent_modes': modes,
        'majorana_generators': 2 * modes,
        'fock_dimension': size,
        'source_kernel_ranks': [kernel.rank() for kernel in kernels],
        'combined_source_kernel_rank': sum(kernels, sp.zeros(modes)).rank(),
        'source_kernels_pairwise_noncommuting': True,
        'source_kernels_noncommuting_with_base': True,
        'pairing_coefficients': ['I/3', '1/2', '1/5'],
        'canonical_anticommutator_identities': 2 * modes * modes,
        'rank_one_subset_coefficients': subset_gram_checks,
        'grouped_multisource_coefficients': len(coefficients),
        'independent_complete_density_grid_checks': interpolation_checks,
        'nonreal_pairing_source_coefficient_checks': pairing_source_checks,
        'positive_coefficient_elimination_pivots': positive_pivots,
        'zero_coefficient_elimination_pivots': zero_pivots,
        'positive_budget_elimination_pivots': budget_positive_pivots,
        'zero_budget_elimination_pivots': budget_zero_pivots,
        'full_saturation_coefficient': rational_string(saturated[0, 0]),
        'full_saturation_annihilator_contacts': 2 * modes,
        'every_coefficient_attains_gram_budget_on_empty_occupation': True,
        'all_coefficient_bounds_and_trace_factorials_pass': True,
        'common_frame_mixed_determinant_invariance': True,
        'physical_spacing_and_all_seven_single_profile_degrees': True,
        'noncommuting_time_words': trace_records,
    }


if __name__ == '__main__':
    receipt = run()
    script = Path(__file__)
    receipt['script_sha256'] = sha256(script.read_bytes()).hexdigest()
    proof = script.with_name('spatial_kernel_sources.md').read_bytes()
    receipt['proof_git_blob'] = sha1(
        b'blob ' + str(len(proof)).encode() + b'\0' + proof).hexdigest()
    receipt['proof_sha256'] = sha256(proof).hexdigest()
    destination = script.with_name('spatial_kernel_sources_certificate.json')
    if destination.exists():
        assert json.loads(destination.read_text()) == receipt
    else:
        destination.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(receipt, indent=2, sort_keys=True))
