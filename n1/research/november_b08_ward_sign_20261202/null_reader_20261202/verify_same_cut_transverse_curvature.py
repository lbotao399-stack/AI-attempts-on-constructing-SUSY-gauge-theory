#!/usr/bin/env python3
"""Exact full-row checks for the original-cut quotient and scalar coefficient.

The all-period proofs are in the companion note. The finite ensembles here
check the literal weighted identities; they are not Wilson gauge quadrature.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform

import sympy as sp


GROUPS: Counter[str] = Counter()


def check(condition: object, group: str) -> None:
    if not bool(condition):
        raise AssertionError(group)
    GROUPS[group] += 1


def equals(left: object, right: object, group: str) -> None:
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        difference = sp.Matrix(left) - sp.Matrix(right)
        check(all(sp.simplify(x) == 0 for x in difference), group)
    else:
        check(sp.simplify(left - right) == 0, group)


def source_checks(cache: Path) -> list[dict[str, str]]:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'same_cut_transverse_curvature_sources.json').read_text())
    results = []
    for row in manifest['sources']:
        data = (cache / row['commit'] / row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable source byte count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA-256')
        check(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
              == row['git_blob_sha1'], 'immutable source Git blob')
        results.append({key: row[key] for key in ['path', 'commit', 'sha256', 'git_blob_sha1']})
    return results


def matrix_inner(left: sp.MatrixBase, right: sp.MatrixBase,
                 weight: sp.MatrixBase) -> sp.Expr:
    """Literal complete trace, canonically expanding exact rational entries."""
    left = left.applyfunc(sp.expand)
    right = right.applyfunc(sp.expand)
    weighted = (weight * right).applyfunc(sp.expand)
    return sp.expand(sum(sp.conjugate(left[a, b]) * weighted[a, b]
                         for a in range(left.rows) for b in range(left.cols)))


def matrix_square(matrix: sp.MatrixBase, weight: sp.MatrixBase) -> sp.Expr:
    return matrix_inner(matrix, matrix, weight)


def original_cut_checks() -> dict[str, object]:
    identity2, identity4 = sp.eye(2), sp.eye(4)
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    equals(gamma0.conjugate().T, gamma0, 'original full spinor frame')
    equals(gamma0 * gamma0, identity4, 'original full spinor frame')
    holonomies = [identity2, -identity2,
                  sp.Matrix([[sp.Rational(3, 5), sp.Rational(4, 5)],
                             [-sp.Rational(4, 5), sp.Rational(3, 5)]]),
                  sp.diag(sp.Rational(5, 13) + sp.I * sp.Rational(12, 13),
                          sp.Rational(5, 13) - sp.I * sp.Rational(12, 13))]
    for holonomy in holonomies:
        equals(holonomy.conjugate().T * holonomy, identity2, 'complete fundamental unitarity')
        equals(holonomy.det(), 1, 'complete fundamental determinant')
        check(sp.im(sp.trace(holonomy)) == 0, 'complete fundamental real trace')
    columns = [sp.Matrix(4, 2, lambda a, b: (
                  sp.Rational((a + 1) * (j + 1) + b + 1, j + 2)
                  + sp.I * sp.Rational((a + 2) * (b + 1) + j + 1, j + 3)))
               for j in range(4)]
    check(all(x != 0 for column in columns for x in column), 'all original spinor outputs retained')
    deficits = [sp.simplify(1 - sp.trace(x) / 2) for x in holonomies]
    for deficit in deficits:
        check(0 <= deficit <= 2, 'complete scalar spectral interval')
    details = []
    for diagonal, off_diagonal in [(5, 3), (5, -3), (7, 0), (11, 10)]:
        check(diagonal > abs(off_diagonal), 'positive original reader weight')
        weight = diagonal * identity4 + off_diagonal * gamma0
        equals(weight * gamma0, gamma0 * weight, 'full reader commutation')
        weights = [matrix_square(column, weight) for column in columns]
        check(all(x > 0 for x in weights), 'complete weighted column positivity')
        norm = sum(weights)
        mean = sp.factor(sum(w * f for w, f in zip(weights, deficits)) / norm)
        second = sp.factor(sum(w * f * f for w, f in zip(weights, deficits)) / norm)
        variance = sp.factor(second - mean * mean)
        direct = sp.factor(sum(matrix_square((f - mean) * column, weight)
                               for f, column in zip(deficits, columns)) / norm)
        equals(direct, variance, 'literal complete scalar projection')
        overlap = sum(matrix_inner(column, (f - mean) * column, weight)
                      for f, column in zip(deficits, columns))
        equals(overlap, 0, 'exact scalar null orthogonality')
        check(variance <= mean * (2 - mean), 'sharp bounded scalar variance')
        equals(mean * (2 - mean) - variance,
               sum(w * f * (2 - f) for w, f in zip(weights, deficits)) / norm,
               'retained positive scalar remainder')
        check(0 <= variance <= 1, 'universal scalar transverse cap')
        for coefficient in [sp.Integer(-2), sp.Integer(0), (1 + sp.I) / 3]:
            shifted = sum(matrix_square((f - coefficient) * column, weight)
                          for f, column in zip(deficits, columns)) / norm
            equals(shifted, variance + sp.Abs(coefficient - mean) ** 2,
                   'complex optimal scalar subtraction')
        auxiliary_weight = sp.kronecker_product(identity2, weight)
        auxiliary_columns = [sp.kronecker_product(identity2, column) for column in columns]
        transported = [sp.kronecker_product(holonomy, column)
                       for holonomy, column in zip(holonomies, columns)]
        auxiliary_norm = sum(matrix_square(column, auxiliary_weight) for column in auxiliary_columns)
        equals(auxiliary_norm, 2 * norm, 'complete auxiliary factor two')
        equals(sum(matrix_square(column, auxiliary_weight) for column in transported),
               auxiliary_norm, 'complete unitary multiplier norm')
        unitary_overlap = sp.expand(sum(matrix_inner(n, v, auxiliary_weight)
                              for n, v in zip(auxiliary_columns, transported)) / auxiliary_norm)
        equals(unitary_overlap, 1 - mean, 'complete auxiliary overlap with null reader')
        centered = [v - unitary_overlap * n for n, v in zip(auxiliary_columns, transported)]
        centered_square = sum(matrix_square(v, auxiliary_weight) for v in centered) / auxiliary_norm
        equals(centered_square, mean * (2 - mean), 'exact full holonomy transverse square')
        equals(sum(matrix_inner(n, v, auxiliary_weight)
                   for n, v in zip(auxiliary_columns, centered)), 0,
               'exact full holonomy null orthogonality')
        chord_square = sum(matrix_square(v - n, auxiliary_weight)
                           for n, v in zip(auxiliary_columns, transported)) / auxiliary_norm
        equals(chord_square, 2 * mean, 'complete uncentered holonomy chord')
        error_centered = [v - n - (unitary_overlap - 1) * n
                          for n, v in zip(auxiliary_columns, transported)]
        equals(sum(matrix_square(v, auxiliary_weight) for v in error_centered) / auxiliary_norm,
               centered_square, 'identity shift stays in exact null direction')
        for upper in [mean, (mean + 2) / 2, sp.Integer(2), sp.Integer(3)]:
            check(upper >= mean, 'admissible mean upper bound')
            cap = upper * (2 - upper) if upper <= 1 else 1
            check(centered_square <= cap and variance <= cap, 'correct piecewise transverse bound')
        details.append({'G_plus': diagonal, 'c1_centered_derivative': off_diagonal,
                        'mean_deficit': str(mean), 'scalar_transverse_square': str(variance),
                        'full_holonomy_transverse_square': str(sp.factor(centered_square))})
    # Both extreme plaquette values remain in the sharp finite positive state.
    equals((0 ** 2 + 2 ** 2) / sp.Integer(2) - 1, 1, 'sharp scalar variance equality')
    check(1 > sp.Integer(3) * (2 - sp.Integer(3)), 'large upper bound cannot enter decreasing branch')
    return {'full_spinor_outputs': 4, 'full_auxiliary_dimension': 2,
            'gauge_values_per_finite_ensemble': 4, 'complete_columns_per_gauge_value': 2,
            'weight_cases': details}



def complete_clover_checks() -> dict[str, object]:
    """Full four-leaf matrices and every auxiliary and spinor output."""
    identity2, identity4 = sp.eye(2), sp.eye(4)
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    weight = 5 * identity4 + 3 * gamma0
    auxiliary_weight = sp.kronecker_product(identity2, weight)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    rotations = [(3 * identity2 + 4 * sp.I * pauli[0]) / 5,
                 (5 * identity2 + 12 * sp.I * pauli[1]) / 13,
                 (15 * identity2 + 8 * sp.I * pauli[2]) / 17]
    spatial_clifford = [sp.diag(sp.I * sigma, sp.I * sigma) for sigma in pauli]
    for rotation in rotations:
        equals(rotation.H * rotation, identity2, 'full clover leaf SU2 unitarity')
        equals(rotation.det(), 1, 'full clover leaf SU2 determinant')
    for clifford in spatial_clifford:
        equals(clifford.H * clifford, identity4, 'complete spatial Clifford norm')
        equals(clifford.H * weight * clifford, weight, 'complete spatial Clifford Ward weight')
    electric = [sp.Matrix(4, 2, lambda a, b:
                        sp.Rational((a + 1) * (j + 1) + b + 1, j + 2)
                        + sp.I * sp.Rational((a + 2) * (b + 1) + j + 1, j + 3))
                for j in range(4)]
    magnetic = [sp.Matrix(4, 2, lambda a, b:
                        sp.Rational((a + 2) ** 2 + j * (b + 1), j + 3)
                        - sp.I * sp.Rational((b + 1) ** 2 + a * (j + 1), j + 2))
                for j in range(4)]
    current = [(e + b).applyfunc(sp.expand) for e, b in zip(electric, magnetic)]
    current_square = sum(matrix_square(x, weight) for x in current)
    coefficient = sp.expand(sum(matrix_inner(x, e, weight)
                                for x, e in zip(current, electric)) / current_square)
    null_columns = [gamma0 * x for x in current]
    transverse_electric = [(gamma0 * (e - coefficient * x)).applyfunc(sp.expand)
                           for x, e in zip(current, electric)]
    source_square = sum(matrix_square(x, weight) for x in transverse_electric)
    complete_gram = sp.Matrix(2, 2, lambda a, b:
        sum(matrix_inner(x, y, weight)
            for x, y in zip([electric, magnetic][a], [electric, magnetic][b])))
    equals(source_square, complete_gram.det() / current_square,
           'original electric Schur scale from complete columns')
    equals(sum(matrix_inner(n, x, weight)
               for n, x in zip(null_columns, transverse_electric)), 0,
           'complete electric transverse null pairing')
    check(source_square > 0, 'strict full electric Schur square')
    leaves = [[rotations[0], rotations[1], rotations[2], identity2],
              [rotations[0].H, rotations[1], rotations[2].H, rotations[0]],
              [rotations[1].H, rotations[2], rotations[0].H, rotations[2]],
              [identity2, rotations[2].H, rotations[0], rotations[1].H]]
    clovers = [(sum((u - u.H for u in row), sp.zeros(2)) / 8).applyfunc(sp.expand)
               for row in leaves]
    scalars = []
    for row, clover in zip(leaves, clovers):
        equals(clover.H, -clover, 'full four-leaf clover antiadjunction')
        equals(sp.trace(clover), 0, 'full four-leaf clover exact trace zero')
        scalar = sp.expand(sp.trace(clover.H * clover) / 2)
        equals(clover.H * clover, scalar * identity2, 'full SU2 clover scalar square')
        leaf_square = sum(1 - (sp.trace(u) / 2) ** 2 for u in row) / 4
        check(scalar <= leaf_square, 'all four clover leaves Cauchy coefficient one quarter')
        scalars.append(scalar)
    details = []
    for source_name, columns in [('null current', null_columns),
                                 ('transverse electric', transverse_electric)]:
        weights = [matrix_square(x, weight) for x in columns]
        norm = sum(weights)
        auxiliary_norm = 2 * norm
        means = [sp.expand(sum(w * (1 - sp.trace(row[p]) / 2)
                              for w, row in zip(weights, leaves)) / norm)
                 for p in range(4)]
        epsilon = max(means)
        check(0 <= epsilon <= 1, 'small-mean clover branch exercised')
        cap = epsilon * (2 - epsilon)
        leaf_moments = [sp.expand(sum(w * (1 - (sp.trace(row[p]) / 2) ** 2)
                                     for w, row in zip(weights, leaves)) / norm)
                        for p in range(4)]
        for moment, mean in zip(leaf_moments, means):
            check(moment <= mean * (2 - mean) <= cap,
                  'complete current leaf Jensen bound')
        products = [sp.kronecker_product(f, x) for f, x in zip(clovers, columns)]
        product_square = sum(matrix_square(x, auxiliary_weight) for x in products) / auxiliary_norm
        equals(product_square, sum(w * s for w, s in zip(weights, scalars)) / norm,
               'full clover auxiliary norm factor two')
        check(product_square <= sum(leaf_moments) / 4 <= cap,
              'actual full clover relative source square')
        equals(sum(matrix_inner(sp.kronecker_product(identity2, n), product, auxiliary_weight)
                   for n, product in zip(null_columns, products)), 0,
               'clover orthogonal to original null source after full auxiliary trace')
        transported_clovers = [(rotations[j % 3] * f * rotations[j % 3].H).applyfunc(sp.expand)
                               for j, f in enumerate(clovers)]
        for old, new in zip(clovers, transported_clovers):
            equals(sp.trace(new), 0, 'spatial clover transport complete trace zero')
            equals(new.H * new, old.H * old, 'spatial clover transport scalar-square preservation')
        forward = [sp.kronecker_product(new - old, x)
                   for new, old, x in zip(transported_clovers, clovers, columns)]
        forward_square = sum(matrix_square(x, auxiliary_weight) for x in forward) / auxiliary_norm
        check(forward_square <= 4 * cap, 'complete spatial forward difference factor four')
        centered_square = sum(matrix_square(x / 2, auxiliary_weight) for x in forward) / auxiliary_norm
        equals(centered_square, forward_square / 4, 'centered spatial difference exact normalization')
        check(centered_square <= cap, 'complete centered spatial difference factor one')
        sums = []
        forward_sums = []
        for j, (f, x) in enumerate(zip(clovers, columns)):
            sum_value = sp.zeros(8, 4)
            sum_forward = sp.zeros(8, 4)
            for plane, clifford in enumerate(spatial_clifford):
                plane_clover = (rotations[plane] * f * rotations[plane].H).applyfunc(sp.expand)
                sum_value += sp.kronecker_product(plane_clover, clifford * x)
                shifted = (rotations[(plane + 1) % 3] * plane_clover
                           * rotations[(plane + 1) % 3].H).applyfunc(sp.expand)
                sum_forward += sp.kronecker_product(shifted - plane_clover, clifford * x)
            sums.append(sum_value)
            forward_sums.append(sum_forward)
        check(sum(matrix_square(x, auxiliary_weight) for x in sums) / auxiliary_norm <= 9 * cap,
              'complete three spatial Clifford planes factor nine')
        check(sum(matrix_square(x, auxiliary_weight) for x in forward_sums) / auxiliary_norm <= 36 * cap,
              'complete three forward spatial planes factor thirty six')
        details.append({'source': source_name, 'source_square': str(norm),
                        'largest_actual_leaf_mean': str(epsilon),
                        'clover_relative_square': str(sp.factor(product_square)),
                        'forward_relative_square': str(sp.factor(forward_square))})
    return {'complete_leaves_per_clover': 4, 'retained_oriented_terms_per_clover': 8,
            'complete_spatial_planes': 3, 'full_auxiliary_dimension': 2,
            'source_cases': details,
            'scope': 'Full auxiliary multiplication at the same cut; no identification with the physical colour-contracted internal heavy mark.'}


def bessel_interval(order: int, beta: Fraction, last: int) -> tuple[Fraction, Fraction]:
    term = (beta / 2) ** order
    for value in range(2, order + 1):
        term /= value
    total = Fraction(0)
    for k in range(last):
        total += term
        term *= (beta / 2) ** 2 / ((k + 1) * (k + order + 1))
    following_ratio = (beta / 2) ** 2 / ((last + 1) * (last + order + 1))
    if not 0 < following_ratio < 1:
        raise AssertionError('invalid positive Bessel tail ratio')
    return total, total + term / (1 - following_ratio)


def bessel_checks() -> list[dict[str, object]]:
    beta = sp.symbols('beta', positive=True)
    first, second = sp.symbols('I1 I2', positive=True)
    third = first - 4 * second / beta
    derivative_ratio = (third + 2 * second / beta) / first - second * (second + first / beta) / first ** 2
    equals(derivative_ratio, 1 - (second / first) ** 2 - 3 * second / (beta * first),
           'exact full Bessel Riccati equation')
    equals(-1 + (second + first / beta) / first - 1 / beta, second / first - 1,
           'original lambda0 logarithmic derivative')
    equals(-(1 / beta + second / first - 1), 1 - second / first - 1 / beta,
           'original complete electric scalar sign')
    barrier = 1 - 3 / (2 * beta)
    equals(1 - barrier ** 2 - 3 * barrier / beta - sp.diff(barrier, beta),
           3 / (4 * beta ** 2), 'strict lower barrier crossing derivative')
    equals((beta + sp.Rational(1, 2)) ** 2 - (beta ** 2 + sp.Rational(9, 4)),
           beta - 2, 'exact upper barrier domain')
    equals((sp.sqrt(1 + sp.Rational(9, 16)) - sp.Rational(3, 4)),
           sp.Rational(1, 2), 'upper root endpoint equality at beta2')
    equals((1 / (2 * beta)) ** 2, 1 / (4 * beta ** 2),
           'projected scalar square factor four improvement')
    results = []
    for value in [2, 3, 4, 8, 12, 16, 32, 64]:
        coupling = Fraction(value)
        first_low, first_high = bessel_interval(1, coupling, 2 * value + 32)
        second_low, second_high = bessel_interval(2, coupling, 2 * value + 32)
        ratio_low, ratio_high = second_low / first_high, second_high / first_low
        check(ratio_low > 1 - Fraction(3, 2) / coupling, 'strict exact Bessel lower barrier enclosure')
        check(ratio_high < 1 - 1 / coupling, 'strict exact Bessel upper barrier enclosure')
        scalar_low = 1 - ratio_high - 1 / coupling
        scalar_high = 1 - ratio_low - 1 / coupling
        check(0 < scalar_low, 'strict positive electric scalar enclosure')
        check(scalar_high < 1 / (2 * coupling), 'strict improved electric scalar enclosure')
        # Store simple outward rational endpoints, never a floating-point value.
        denominator = 1 << 40
        lo = scalar_low.numerator * denominator // scalar_low.denominator
        hi = -((-scalar_high.numerator * denominator) // scalar_high.denominator)
        check(Fraction(lo, denominator) <= scalar_low <= scalar_high <= Fraction(hi, denominator),
              'outward rational scalar receipt enclosure')
        results.append({'beta': value, 'scalar_lower_numerator': lo,
                        'scalar_upper_numerator': hi, 'denominator': denominator,
                        'positive_series_terms_per_Bessel': 2 * value + 32})
    return results


def annihilator(mode: int) -> sp.Matrix:
    result = sp.zeros(8)
    for source in range(8):
        if source & (1 << mode):
            target = source ^ (1 << mode)
            result[target, source] = (-1) ** ((source & ((1 << mode) - 1)).bit_count())
    return result


def gaussian_transversality_checks() -> dict[str, object]:
    canonical = [annihilator(i) for i in range(3)]
    for i in range(3):
        for j in range(3):
            equals(canonical[i] * canonical[j].T + canonical[j].T * canonical[i],
                   sp.eye(8) if i == j else sp.zeros(8), 'full three-mode canonical contacts')
    kernel = sp.Matrix([[sp.Rational(3, 4), sp.Rational(1, 4)],
                        [sp.Rational(1, 4), sp.Rational(3, 4)]])
    half_density = sp.diag(*[sp.Integer(2) ** (-s.bit_count()) for s in range(8)],
                           *[sp.Integer(2) ** (s.bit_count() - 3) for s in range(8)])
    transfer = half_density * sp.kronecker_product(kernel, sp.eye(8)) * half_density
    equals(transfer.T, transfer, 'complete Gaussian transfer selfadjointness')
    check(transfer.is_positive_definite, 'complete Gaussian transfer positivity')
    bosonic_row = sp.diag(sp.Rational(1, 2), 2)
    elementary = [sp.kronecker_product(bosonic_row, c) for c in canonical]
    elementary += [x.T for x in elementary]
    cubic = -canonical[0] * canonical[1] * canonical[2] + canonical[0] * canonical[1].T * canonical[2].T
    expected_cubic = sp.zeros(8)
    expected_cubic[0, 7] = 1
    expected_cubic[6, 1] = 1
    equals(cubic, expected_cubic, 'both exact differentiated-density terms')
    differentiated = sp.kronecker_product(bosonic_row ** 3, cubic)
    check(all(transfer[a, b] == 0 for a in range(16) for b in range(16)
              if a % 8 != b % 8), 'transfer retains every occupation pattern')
    for elementary_row in elementary:
        check(all(elementary_row[a, b] == 0 for a in range(16) for b in range(16)
                  if ((a % 8) ^ (b % 8)) not in [1, 2, 4]), 'complete elementary one-occupation support')
    for marked in [differentiated, differentiated.T]:
        check(all(marked[a, b] == 0 for a in range(16) for b in range(16)
                  if ((a % 8) ^ (b % 8)) != 7), 'complete differentiated three-occupation support')
    periods = []
    for period in [36, 39, 48]:
        time = period // 3
        left, right = transfer ** (period - time), transfer ** time
        partition = sp.trace(transfer ** period)
        check(partition > 0, 'complete sixteen-state ordinary partition')
        for marked in [differentiated, differentiated.T]:
            for elementary_row in elementary:
                equals(sp.trace(left * marked.T * right * elementary_row), 0,
                       'full two-arc differentiated elementary mixed zero')
        marked_square = sum(sp.trace(left * marked.T * right * marked)
                            for marked in [differentiated, differentiated.T])
        elementary_square = sum(sp.trace(left * row.T * right * row) for row in elementary)
        check(marked_square > 0 and elementary_square > 0, 'complete retained source squares')
        check(marked_square / elementary_square >= sp.Rational(4225, 1834827) * sp.Rational(24, 7) ** time,
              'unchanged full Gaussian transverse ratio lower bound')
        periods.append({'N': period, 't': time, 'complete_mixed_pairs': 12})
    return {'complete_bosonic_values': 2, 'complete_canonical_modes': 3,
            'complete_fock_states': 8, 'complete_slice_states': 16,
            'complete_elementary_rows': 6, 'complete_differentiated_rows': 2,
            'direct_trace_periods': periods,
            'scope': 'Existing consistent auxiliary Gaussian-slice model; not Wilson gauge quadrature.'}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    sources = source_checks(args.source_cache)
    curvature = original_cut_checks()
    clover = complete_clover_checks()
    bessel = bessel_checks()
    gaussian = gaussian_transversality_checks()
    here = Path(__file__).resolve().parent
    record = {'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
              'groups': dict(sorted(GROUPS.items())),
              'complete_curvature_fixture': curvature,
              'complete_clover_fixture': clover,
              'exact_bessel_coefficient_enclosures': bessel,
              'complete_gaussian_transversality_fixture': gaussian,
              'immutable_source_files': sources,
              'proof_sha256': hashlib.sha256((here / 'same_cut_transverse_curvature.md').read_bytes()).hexdigest(),
              'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'source_manifest_sha256': hashlib.sha256((here / 'same_cut_transverse_curvature_sources.json').read_bytes()).hexdigest(),
              'python': platform.python_version(), 'sympy': sp.__version__,
              'scope': 'Exact finite full-row variance, unitary-auxiliary, complete-clover, electric-Schur, scalar Bessel and Gaussian transversality checks; all-period proofs are in the note. No original interacting gauge integral, physical heavy-residual closure, score increment or Lean certification.'}
    text = json.dumps(record, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
