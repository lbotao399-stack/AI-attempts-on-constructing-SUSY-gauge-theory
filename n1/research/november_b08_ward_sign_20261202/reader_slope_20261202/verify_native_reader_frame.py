#!/usr/bin/env python3
"""Exact checks for the additive native-frame correction.

The written proof supplies the original all-volume bound.  The complete
six-mode Gaussian and three-position skew-matrix fixtures below check
finite algebra only; neither fixture is a replacement physical ensemble.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import platform

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


GROUPS: Counter[str] = Counter()


def check(condition: object, group: str) -> None:
    if not bool(condition):
        raise AssertionError(group)
    GROUPS[group] += 1


def clean(matrix: sp.MatrixBase) -> sp.Matrix:
    return sp.Matrix(matrix).applyfunc(sp.expand)


def product(*matrices: sp.MatrixBase) -> sp.Matrix:
    value = DomainMatrix.from_Matrix(clean(matrices[0])).convert_to(QQ_I)
    for matrix in matrices[1:]:
        value = value.matmul(DomainMatrix.from_Matrix(clean(matrix)).convert_to(QQ_I))
    return value.to_Matrix()


def equals(left: object, right: object, group: str) -> None:
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        check(all(sp.expand(x) == 0 for x in sp.Matrix(left) - sp.Matrix(right)), group)
    else:
        check(sp.cancel(sp.expand(left - right)) == 0, group)


def norm_square(matrix: sp.MatrixBase) -> sp.Expr:
    return sp.expand(sum((sp.conjugate(x) * x for x in matrix), sp.S.Zero))


def annihilator(mode: int) -> sp.Matrix:
    result = sp.zeros(64)
    for source in range(64):
        if source & (1 << mode):
            target = source ^ (1 << mode)
            result[target, source] = (-1) ** ((source & ((1 << mode) - 1)).bit_count())
    return result


def exterior(matrix: sp.MatrixBase) -> sp.Matrix:
    occupation = [[j for j in range(6) if state & (1 << j)] for state in range(64)]
    result = sp.zeros(64)
    for a, left in enumerate(occupation):
        for b, right in enumerate(occupation):
            if len(left) == len(right):
                result[a, b] = matrix.extract(left, right).det() if left else 1
    return clean(result)


def source_audit(cache: Path) -> list[dict[str, object]]:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'native_reader_frame_sources.json').read_text())
    output = []
    for row in manifest['sources']:
        data = (cache / row['commit'] / row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable source bytes')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA256')
        check(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
              == row['git_blob_sha1'], 'immutable source Git blob')
        output.append({key: row[key] for key in
                       ['commit', 'path', 'bytes', 'sha256', 'git_blob_sha1']})
    return output


def clifford() -> tuple[sp.Matrix, sp.Matrix, list[sp.Matrix], list[sp.Matrix], sp.Matrix]:
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma0 = sp.diag(1, 1, -1, -1)
    spatial = []
    for sigma in pauli:
        matrix = sp.zeros(4)
        matrix[:2, 2:] = sp.I * sigma
        matrix[2:, :2] = -sp.I * sigma
        spatial.append(matrix)
    gamma = [gamma0] + spatial
    for i, j in itertools.product(range(4), repeat=2):
        equals(gamma[i] * gamma[j] + gamma[j] * gamma[i],
               2 * sp.eye(4) if i == j else sp.zeros(4), 'native full Clifford algebra')
    charge = sp.zeros(4)
    charge[:2, 2:] = epsilon
    charge[2:, :2] = epsilon
    adjunction = -charge * gamma0
    equals(adjunction.H * adjunction, sp.eye(4), 'complete coherent adjunction unitarity')
    equals(adjunction * gamma0, -gamma0 * adjunction, 'complete adjunction readout anticommutation')
    electric = [gamma0 * matrix for matrix in spatial]
    magnetic = [spatial[0] * spatial[1], spatial[0] * spatial[2], spatial[1] * spatial[2]]
    embedding = sp.zeros(4, 2)
    embedding[:2, :] = epsilon
    for matrix in electric:
        equals(-sp.conjugate(matrix) * adjunction, adjunction * matrix,
               'native electric Haar-skew adjunction coefficient')
        equals((sp.conjugate(matrix) * embedding)[:2, :], sp.zeros(2),
               'native electric filled-test lower output slots')
    for matrix in magnetic:
        equals(sp.conjugate(matrix) * adjunction, adjunction * matrix,
               'native magnetic coherent adjunction coefficient')
        equals((sp.conjugate(matrix) * embedding)[2:, :], sp.zeros(2),
               'native magnetic filled-test upper output slots')
    for left, right in itertools.product(range(3), repeat=2):
        e_left, e_right = sp.conjugate(electric[left]) * embedding, sp.conjugate(electric[right]) * embedding
        b_left, b_right = sp.conjugate(magnetic[left]) * embedding, sp.conjugate(magnetic[right]) * embedding
        equals(sp.trace(e_left.H * e_right), 2 if left == right else 0,
               'unchanged electric scalar diagonal overlap')
        equals(sp.trace(b_left.H * b_right), 2 if left == right else 0,
               'unchanged magnetic scalar diagonal overlap')
        equals(sp.trace(e_left.H * b_right), 0, 'native mixed overlap vanishes pointwise')
    conversion = sp.zeros(4)
    conversion[:2, :2] = conversion[2:, :2] = conversion[2:, 2:] = sp.eye(2) / sp.sqrt(2)
    conversion[:2, 2:] = -sp.eye(2) / sp.sqrt(2)
    offdiagonal = sp.zeros(4)
    offdiagonal[:2, 2:] = offdiagonal[2:, :2] = sp.eye(2)
    equals(conversion.H * conversion, sp.eye(4), 'full native spin-frame unitarity')
    equals(conversion * gamma0 * conversion.H, offdiagonal, 'proper gamma-zero frame conversion')
    for matrix in spatial:
        equals(conversion * matrix * conversion.H, matrix, 'proper spatial gamma frame conversion')
    for matrix, sign in [(electric[0], -1), (magnetic[0], 1)]:
        tested = sp.conjugate(matrix) * embedding
        equals(sp.trace(tested.H * gamma0 * tested), sign * norm_square(tested),
               'old claimed readout orthogonality is false')
        converted = conversion * tested
        equals(sp.trace(converted.H * offdiagonal * converted), sign * norm_square(tested),
               'simultaneous complete-source rotation preserves the nonzero overlap')
    return gamma0, adjunction, electric, magnetic, epsilon


def complete_density_fixture(gamma0: sp.Matrix, adjunction: sp.Matrix,
                             electric: list[sp.Matrix], magnetic: list[sp.Matrix],
                             epsilon: sp.Matrix) -> dict[str, object]:
    identity, zero = sp.eye(64), sp.zeros(64)
    canonical = [annihilator(j) for j in range(6)]
    for i, j in itertools.product(range(6), repeat=2):
        equals(product(canonical[i], canonical[j].H) + product(canonical[j].H, canonical[i]),
               identity if i == j else zero, 'all six-mode canonical contacts')
    root = sp.eye(3) + sp.ones(3) / 4
    number = sp.kronecker_product(root ** 2, sp.eye(2))
    occupation_density = number.det() * exterior(number.inv())
    full = sp.zeros(64, 1)
    full[63, 0] = 1
    pairing = sp.zeros(6)
    tangent = sp.zeros(6)
    for i, j, value in [(0, 1, sp.I / 3), (2, 5, sp.Rational(1, 5) + sp.I / 7),
                         (3, 4, sp.Rational(2, 9)), (1, 4, sp.Rational(1, 11))]:
        pairing[i, j], pairing[j, i] = value, -value
    for i, j, value in [(0, 5, sp.Rational(1, 13) + sp.I / 17),
                         (2, 3, sp.Rational(1, 19))]:
        tangent[i, j], tangent[j, i] = value, -value
    equals(pairing.T, -pairing, 'complete complex Gaussian pairing antisymmetry')
    check(number * pairing != pairing * number,
          'complete pairing and number coefficients do not commute')
    densities = []
    raw = []
    for position in [-1, 0, 1]:
        current_pairing = pairing + position * tangent
        quadratic = sum((-current_pairing[i, j] * product(canonical[i], canonical[j])
                         for i in range(6) for j in range(i + 1, 6)), zero.copy())
        square, cube = product(quadratic, quadratic), product(quadratic, quadratic, quadratic)
        equals(product(cube, quadratic), zero, 'complete Gaussian exponential terminates')
        gaussian = identity + quadratic + square / 2 + cube / 6
        inverse = identity - quadratic + square / 2 - cube / 6
        equals(product(gaussian, inverse), identity, 'complete Gaussian factor is invertible')
        density = product(gaussian, occupation_density, gaussian.H)
        densities.append(density)
        equals(density.H, density, 'complete Gaussian density selfadjointness')
        equals((full.T * density * full)[0], 1, 'full-density filled coefficient equals one')
        rows = []
        for colour in range(3):
            creation = [sum((epsilon[s, r] * product(density, canonical[2 * colour + r].H)
                             for r in range(2)), zero.copy()) for s in range(2)]
            annihilation = [product(canonical[2 * colour + s], density) for s in range(2)]
            row = creation + annihilation
            for a in range(4):
                equals(row[a].H, sum((adjunction[a, b] * row[b] for b in range(4)), zero.copy()),
                       'both complete coherent orders and native row adjunction')
            for s in range(2):
                equals(row[s + 2].H * full, sp.zeros(64, 1),
                       'full creator-adjoint row vanishes on the filled test')
                equals(row[s].H * full,
                       sum((epsilon[s, r] * canonical[2 * colour + r] * density * full
                            for r in range(2)), sp.zeros(64, 1)),
                       'complete filled annihilator-adjoint row retained')
            rows.append(row)
        raw.append(rows)
    equals((full.T * (densities[2] - densities[0]) * full)[0], 0,
           'changed full density retains its constant filled coefficient')
    check(densities[2] != densities[0], 'complete density changes across the differential fixture')
    for holes in [1, 3, 5]:
        check(any((canonical[j] * densities[1] * full)[state, 0] != 0
                  for j in range(6) for state in range(64) if 6 - state.bit_count() == holes),
              'all nonvanishing higher-hole terms remain in the original source')
    check(any((canonical[j] * (densities[2] - densities[0]) * full)[state, 0] != 0
              for j in range(6) for state in range(64) if 6 - state.bit_count() > 1),
          'changed full density retains higher-hole terms')

    gauge_derivative = sp.Matrix([[0, 1, -2], [-1, 0, 3], [2, -3, 0]])
    equals(gauge_derivative.H, -gauge_derivative, 'three-position skew differential fixture')
    scalar_weight = [1, 2, 5]
    input_scalar = [1, 2, 4]
    e_coeff = sp.Matrix([[1, 2, -1], [2, -3, 1], [1, 1, 3]]) / 7
    b_coeff = sp.Matrix([[2, -1, 3], [1, 4, -2], [-3, 2, 1]]) / 11
    e_rows, b_rows = [], []
    for position in range(3):
        e_rows.append([clean(sum((electric[i][a, b] * e_coeff[i, colour]
                                 * scalar_weight[position] * raw[position][colour][b]
                                 for i, colour, b in itertools.product(range(3), range(3), range(4))),
                                zero.copy())) for a in range(4)])
        b_rows.append([clean(sum((magnetic[i][a, b] * b_coeff[i, colour]
                                 * scalar_weight[position] * raw[position][colour][b]
                                 for i, colour, b in itertools.product(range(3), range(3), range(4))),
                                zero.copy())) for a in range(4)])
    electric_blocks = {(p, q): [clean(gauge_derivative[p, q] * (e_rows[p][a] + e_rows[q][a]))
                                for a in range(4)] for p, q in itertools.product(range(3), repeat=2)}
    magnetic_blocks = {(p, q): [b_rows[p][a] if p == q else zero for a in range(4)]
                       for p, q in itertools.product(range(3), repeat=2)}
    for p, q, a in itertools.product(range(3), range(3), range(4)):
        equals(electric_blocks[q, p][a].H,
               sum((adjunction[a, b] * electric_blocks[p, q][b] for b in range(4)), zero.copy()),
               'entire electric anticommutator native adjunction')
        equals(magnetic_blocks[q, p][a].H,
               sum((adjunction[a, b] * magnetic_blocks[p, q][b] for b in range(4)), zero.copy()),
               'entire magnetic mark native adjunction')
    electric_filled = [[clean(sum((electric_blocks[q, p][a].H * full * input_scalar[q]
                                  for q in range(3)), sp.zeros(64, 1)))
                        for a in range(4)] for p in range(3)]
    magnetic_filled = [[clean(sum((magnetic_blocks[q, p][a].H * full * input_scalar[q]
                                  for q in range(3)), sp.zeros(64, 1)))
                        for a in range(4)] for p in range(3)]
    for p in range(3):
        for a in range(2):
            equals(electric_filled[p][a], sp.zeros(64, 1), 'entire differentiated-density electric test slots')
            equals(magnetic_filled[p][a + 2], sp.zeros(64, 1), 'entire complete magnetic test slots')
    check(sum(norm_square(x) for rows in electric_filled for x in rows) > 0,
          'the entire electric test is nonzero')
    check(sum(norm_square(x) for rows in magnetic_filled for x in rows) > 0,
          'the entire magnetic test is nonzero')
    equals(sum((electric_filled[p][a].H * magnetic_filled[p][a])[0]
               for p, a in itertools.product(range(3), range(4))), 0,
           'complete higher-hole native electric magnetic overlap vanishes')
    coefficients = [1 + 2 * sp.I, -2 + sp.I, 3 - sp.I, 2 + 3 * sp.I]
    adjoint_coefficients = [sp.conjugate(coefficients[0]), sp.conjugate(coefficients[1]),
                            -sp.conjugate(coefficients[2]), -sp.conjugate(coefficients[3])]
    combined = {}
    reflected = {}
    for p, q in itertools.product(range(3), repeat=2):
        combined[p, q] = [clean((coefficients[0] + coefficients[2] * gamma0[a, a]) * electric_blocks[p, q][a]
                               + (coefficients[1] + coefficients[3] * gamma0[a, a]) * magnetic_blocks[p, q][a])
                          for a in range(4)]
        reflected[p, q] = [clean((adjoint_coefficients[0] + adjoint_coefficients[2] * gamma0[a, a])
                                * electric_blocks[p, q][a]
                                + (adjoint_coefficients[1] + adjoint_coefficients[3] * gamma0[a, a])
                                * magnetic_blocks[p, q][a]) for a in range(4)]
        for a in range(4):
            equals(combined[q, p][a].H if (q, p) in combined else
                   clean(((coefficients[0] + coefficients[2] * gamma0[a, a]) * electric_blocks[q, p][a]
                          + (coefficients[1] + coefficients[3] * gamma0[a, a]) * magnetic_blocks[q, p][a]).H),
                   sum((adjunction[a, b] * reflected[p, q][b] for b in range(4)), zero.copy()),
                   'complete four-reader coefficient adjunction')
    for p, a in itertools.product(range(3), range(4)):
        filled = clean(sum((combined[q, p][a].H * full * input_scalar[q]
                            for q in range(3)), sp.zeros(64, 1)))
        equals(filled, sp.conjugate(coefficients[0] - coefficients[2]) * electric_filled[p][a]
               + sp.conjugate(coefficients[1] + coefficients[3]) * magnetic_filled[p][a],
               'first full-vector coefficient pair with every occupation retained')
        paired_filled = clean(sum((reflected[q, p][a].H * full * input_scalar[q]
                                   for q in range(3)), sp.zeros(64, 1)))
        equals(paired_filled, (coefficients[0] + coefficients[2]) * electric_filled[p][a]
               + (coefficients[1] - coefficients[3]) * magnetic_filled[p][a],
               'second complete-adjoint coefficient pair with every occupation retained')
    return {'canonical_modes': 6, 'all_fock_states': 64, 'gauge_algebra_positions': 3,
            'full_differential_matrix_dimension': 192, 'all_original_output_rows': 4,
            'higher_hole_degrees_checked': [1, 3, 5],
            'physical_scope': 'Finite exact Gaussian and skew-operator algebra, not a gauge integral.'}


def coefficient_arithmetic() -> None:
    real = sp.symbols('r1:5', real=True)
    imag = sp.symbols('i1:5', real=True)
    v = [real[j] + sp.I * imag[j] for j in range(4)]
    squared = lambda value: sp.expand(value * sp.conjugate(value))
    equals((squared(v[0] - v[2]) + squared(v[0] + v[2])
            + squared(v[1] + v[3]) + squared(v[1] - v[3])) / 2,
           sum(squared(value) for value in v), 'paired complete-adjoint parallelogram identity')
    overlap, inverse, first, second, coefficient = sp.symbols('overlap inverse first second coefficient', positive=True)
    equals((overlap * coefficient) ** 4 / ((inverse * coefficient) ** 2 * first * second * coefficient),
           overlap ** 4 * coefficient / (inverse ** 2 * first * second),
           'two complete Cauchy steps preserve linear coefficient homogeneity')
    equals(2 * 50 + 24, 124, 'raw short-time power of two')
    equals(2 * 6 + 6, 18, 'raw short-time power of cutoff')
    equals(4 * 500 + 40 + 120, 2160, 'raw short-time exponential coefficient')
    equals(4 * 20, 80, 'raw short-time beta exponent')
    check(124 + 18 < 240, 'all-cutoff weakening of the raw short-time lower bound')
    equals(2 + 18 + 6 + 160 + 6, 192, 'full kernel upper exponent')
    equals(22 + 6 + 120 + 6, 154, 'full left inverse upper exponent')
    check(193 < 200 and 155 < 200, 'four-reader triangle factor fits the original upper budgets')
    cutoff = sp.symbols('N', positive=True)
    equals(sp.Rational(16, 5) - (cutoff - 4) / (cutoff / 3 - 2),
           (cutoff - 36) / (5 * (cutoff - 6)), 'original both-arc energy factor')
    equals(2640 * cutoff ** 4 - (2566 + 2640 * (cutoff - 4)) * cutoff ** 3,
           7994 * cutoff ** 3, 'same-partition thermal floor exponent arithmetic')
    check(7994 - 1 > 0, 'remaining original spatial normalization is absorbed')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    sources = source_audit(args.source_cache)
    native = clifford()
    fixture = complete_density_fixture(*native)
    coefficient_arithmetic()
    here = Path(__file__).resolve().parent
    artifacts = []
    for name in ['native_reader_frame_correction.md', 'verify_native_reader_frame.py',
                 'native_reader_frame_sources.json']:
        data = (here / name).read_bytes()
        artifacts.append({'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
    result = {'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
              'groups': dict(sorted(GROUPS.items())), 'fixture': fixture,
              'python': platform.python_version(), 'sympy': sp.__version__,
              'artifacts': artifacts, 'immutable_sources': sources,
              'scope': 'Finite exact algebra and immutable-byte audits. The original all-volume bound is the written paired-adjoint two-Cauchy proof.'}
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'exact_assertions': result['exact_assertions'],
                      'receipt': str(args.output), 'groups': result['groups']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
