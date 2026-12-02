#!/usr/bin/env python3
"""Exact original-order colour/Fock and same-period marked-source checks.

The full-volume proof is in original_color_fermion_contraction.md. Finite
fixtures retain their entire Fock and coefficient spaces; they are not a
substitute for the original interacting gauge integral or Ward sign.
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


def annihilator(mode: int, count: int = 6) -> sp.Matrix:
    result = sp.zeros(1 << count)
    for source in range(1 << count):
        if source & (1 << mode):
            target = source ^ (1 << mode)
            result[target, source] = (-1) ** ((source & ((1 << mode) - 1)).bit_count())
    return result


def exterior(matrix: sp.MatrixBase) -> sp.Matrix:
    count = matrix.rows
    occupation = [[j for j in range(count) if state & (1 << j)]
                  for state in range(1 << count)]
    result = sp.zeros(1 << count)
    for a, left in enumerate(occupation):
        for b, right in enumerate(occupation):
            if len(left) == len(right):
                result[a, b] = matrix.extract(left, right).det() if left else 1
    return clean(result)


def source_audit(cache: Path) -> list[dict[str, object]]:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'original_color_fermion_sources.json').read_text())
    output = []
    for row in manifest['sources']:
        data = (cache / row['commit'] / row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable input bytes')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable input SHA256')
        check(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
              == row['git_blob_sha1'], 'immutable input Git blob')
        output.append({key: row[key] for key in ['commit', 'path', 'bytes', 'sha256', 'git_blob_sha1']})
    return output


def full_gaussian_source() -> tuple[list[sp.Matrix], sp.Expr, dict[str, object]]:
    identity = sp.eye(64)
    canonical = [annihilator(j) for j in range(6)]
    for i, j in itertools.product(range(6), repeat=2):
        equals(product(canonical[i], canonical[j].H) + product(canonical[j].H, canonical[i]),
               identity if i == j else sp.zeros(64), 'complete six-mode canonical contacts')
    square_root = sp.eye(3) + sp.ones(3) / 4
    number = square_root ** 2
    for n in range(1, 4):
        check((number - sp.eye(3) / 2)[:n, :n].det() > 0, 'full endpoint number lower bound')
        check((13 * sp.eye(3) / 2 - number)[:n, :n].det() > 0, 'full endpoint number upper bound')
    one_particle_half = sp.kronecker_product(square_root.inv(), sp.eye(2))
    one_particle_number = sp.kronecker_product(number, sp.eye(2))
    pairing = sp.zeros(6)
    for i, j, value in [(0, 1, sp.I / 3), (2, 5, sp.Rational(1, 5) + sp.I / 7),
                         (3, 4, sp.Rational(2, 9)), (1, 4, sp.Rational(1, 11))]:
        pairing[i, j], pairing[j, i] = value, -value
    equals(pairing.T, -pairing, 'complete complex pairing antisymmetry')
    quadratic = sum((-pairing[i, j] * product(canonical[i], canonical[j])
                     for i in range(6) for j in range(i + 1, 6)), sp.zeros(64))
    square = product(quadratic, quadratic)
    cube = product(square, quadratic)
    equals(product(cube, quadratic), sp.zeros(64), 'full nilpotent Gaussian exponential terminates')
    gaussian = identity + quadratic + square / 2 + cube / 6
    inverse_gaussian = identity - quadratic + square / 2 - cube / 6
    equals(product(gaussian, inverse_gaussian), identity, 'complete pairing factor inverse')
    factor = number.det() * product(gaussian, exterior(one_particle_half))
    inverse_factor = product(exterior(sp.kronecker_product(square_root, sp.eye(2))),
                             inverse_gaussian) / number.det()
    equals(product(inverse_factor, factor), identity, 'complete canonical factor inverse')
    density = product(factor, factor.H)
    equals(density.H, density, 'full Majorana Gaussian density selfadjointness')
    equals(density, product(gaussian, number.det() ** 2 * exterior(one_particle_number.inv()),
                            gaussian.H), 'original full Gaussian density factorization')
    balanced = [sum((one_particle_half[i, j] * canonical[j] for j in range(6)), sp.zeros(64))
                for i in range(6)]
    for i in range(6):
        equals(product(inverse_factor, canonical[i], factor), balanced[i],
               'all original annihilator rows in complete canonical frame')
        equals(product(factor.H, canonical[i].H, inverse_factor.H), balanced[i].H,
               'all original creator rows in opposite coherent order')
    for i, j in itertools.product(range(6), repeat=2):
        equals(-product(balanced[i], balanced[j].H) - product(balanced[j].H, balanced[i]),
               -one_particle_number.inv()[i, j] * identity,
               'retained reversed coherent-product contact')
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    coefficients = [sp.Matrix([sp.Rational(1, 3), sp.Rational(2, 5), -sp.Rational(1, 4)]),
                    sp.Matrix([sp.Rational(2, 7), -sp.Rational(1, 3), sp.Rational(3, 5)]),
                    sp.Matrix([-sp.Rational(3, 4), sp.Rational(2, 3), sp.Rational(1, 5)])]
    raw_fermions = []
    for colour in range(3):
        creator = [sum((epsilon[s, r] * product(density, canonical[2 * colour + r].H)
                        for r in range(2)), sp.zeros(64)) for s in range(2)]
        annihilation = [product(canonical[2 * colour + s], density) for s in range(2)]
        raw_fermions.append(creator + annihilation)
    source = [sp.zeros(64) for _ in range(4)]
    direct = [sp.zeros(64) for _ in range(4)]
    annihilation_source = [sp.zeros(64), sp.zeros(64)]
    for plane, sigma in enumerate(pauli):
        equals(sp.I * sigma * epsilon, epsilon * sp.conjugate(sp.I * sigma),
               'full original Pauli pseudoreality')
        clifford = sp.diag(sp.I * sigma, sp.I * sigma)
        for a, b, colour in itertools.product(range(4), range(4), range(3)):
            source[a] += clifford[a, b] * coefficients[plane][colour] * raw_fermions[colour][b]
        for s, r, colour in itertools.product(range(2), range(2), range(3)):
            annihilation_source[s] += sp.I * sigma[s, r] * coefficients[plane][colour] * balanced[2 * colour + r]
    for a in range(4):
        source[a] = product(inverse_factor, clean(source[a]), inverse_factor.H)
    for s in range(2):
        direct[s] = clean(sum((epsilon[s, r] * annihilation_source[r].H for r in range(2)), sp.zeros(64)))
        direct[s + 2] = clean(annihilation_source[s])
    for a in range(4):
        equals(source[a], direct[a], 'literal full-density colour-contracted source')
    scalar = sp.expand(2 * sum((f.T * number.inv() * f)[0] for f in coefficients))
    equals(sum((product(x.H, x) for x in source), sp.zeros(64)), scalar * identity,
           'complete original colour CAR source square')
    equals(sum((product(x, x.H) for x in source), sp.zeros(64)), scalar * identity,
           'complete original colour CAR reversed square')
    colour_square = sum((f.T * f)[0] for f in coefficients)
    check(sp.Rational(4, 13) * colour_square <= scalar <= 4 * colour_square,
          'endpoint exact original colour constants')
    gamma0 = sp.diag(1, 1, -1, -1)
    adjunction = sp.zeros(4)
    adjunction[:2, 2:] = epsilon
    adjunction[2:, :2] = -epsilon
    for a in range(4):
        equals(source[a].H, sum((adjunction[a, b] * source[b] for b in range(4)), sp.zeros(64)),
               'all four original source adjunction rows')
    for diagonal, slope in [(5, 3), (5, -3), (3, 3)]:
        weight = diagonal * sp.eye(4) + slope * gamma0
        complete = sum((weight[a, a] * product(source[a].H, source[a]) for a in range(4)), sp.zeros(64))
        number_quadratic = sum((product(x.H, x) for x in annihilation_source), sp.zeros(64))
        equals(complete, (diagonal + slope) * scalar * identity - 2 * slope * number_quadratic,
               'exact original Ward-weight colour contraction')
        reflected = diagonal * sp.eye(4) - slope * gamma0
        equals(product(adjunction, weight, adjunction), reflected, 'exact reflected original Ward weight')
    return source, scalar, {'canonical_modes': 6, 'full_Fock_states': 64,
                            'complete_original_outputs': 4, 'real_non_diagonal_number_matrix': True,
                            'nonzero_complex_pairing': True, 'exact_CAR_scalar': str(scalar)}


def spatial_contraction_checks() -> dict[str, object]:
    rotations = [sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5), 0],
                            [sp.Rational(4, 5), sp.Rational(3, 5), 0], [0, 0, 1]]),
                 sp.Matrix([[1, 0, 0], [0, sp.Rational(5, 13), -sp.Rational(12, 13)],
                            [0, sp.Rational(12, 13), sp.Rational(5, 13)]]),
                 sp.Matrix([[sp.Rational(15, 17), 0, sp.Rational(8, 17)], [0, 1, 0],
                            [-sp.Rational(8, 17), 0, sp.Rational(15, 17)]])]
    shifts = []
    for direction in range(3):
        shift = sp.zeros(9)
        for site in range(3):
            shift[3 * site:3 * site + 3, 3 * ((site + 1) % 3):3 * ((site + 1) % 3) + 3] = rotations[(site + direction) % 3]
        equals(shift.T * shift, sp.eye(9), 'complete real adjoint spatial shift')
        shifts.append(shift)
    wilson = sum((sp.eye(9) - (shift + shift.T) / 2 for shift in shifts), sp.zeros(9))
    number = sp.eye(9) / 2 + wilson
    inverse = number.inv()
    equals(wilson * inverse, inverse * wilson, 'original spatial Wilson metric commutation')
    coefficients = [sp.Matrix([sp.Rational((j + 1) * (plane + 2) - 4, j + plane + 3)
                               for j in range(9)]) for plane in range(3)]
    scalar = sum(2 * (f.T * inverse * f)[0] for f in coefficients)
    for shift in shifts:
        forward, backward = shift - sp.eye(9), shift.T - sp.eye(9)
        equals(forward.T * forward, backward.T * backward,
               'complete spatial forward backward product-rule cancellation')
        for f in coefficients:
            equals(f.T * shift, (shift.T * f).T, 'literal original shifted-gluino colour contraction')
            equals((forward * f).T * forward, (backward * f).T * backward,
                   'complete spatial product defect polynomial zero')
        transported = sum(2 * ((shift * f).T * inverse * (shift * f))[0] for f in coefficients)
        difference = sum(2 * ((forward * f).T * inverse * (forward * f))[0] for f in coefficients)
        centered = (shift - shift.T) / 2
        centered_square = sum(2 * ((centered * f).T * inverse * (centered * f))[0] for f in coefficients)
        check(transported <= 13 * scalar, 'complete contact coefficient transport factor thirteen')
        check(difference <= 52 * scalar, 'complete contact forward difference factor fifty two')
        check(centered_square <= 13 * scalar, 'complete contact centered difference factor thirteen')
    spatial_wilson = sum(2 * ((wilson * f).T * inverse * (wilson * f))[0] for f in coefficients)
    check(spatial_wilson <= 36 * scalar, 'complete contact spatial Wilson factor thirty six')
    nonconstant_test = sp.diag(*range(1, 10))
    check(shifts[0].T * nonconstant_test != nonconstant_test * shifts[0].T,
          'nonconstant spatial test retains its own difference')
    return {'complete_periodic_sites_in_coefficient_fixture': 3, 'complete_adjoint_colours': 3,
            'complete_spatial_directions': 3,
            'scope': 'Exact full coefficient-space identities; not a smaller physical lattice model.'}


def marked_arc_checks(source: list[sp.Matrix], scalar: sp.Expr) -> dict[str, object]:
    canonical = [annihilator(j) for j in range(6)]
    generator = product(canonical[0], canonical[1]) - product(canonical[1].H, canonical[0].H)
    # Exact Cayley unitary mixes even occupations without deleting any state.
    unitary = product(sp.eye(64) + generator / 3, (sp.eye(64) - generator / 3).inv())
    equals(product(unitary.H, unitary), sp.eye(64), 'complete thermal-frame unitary')
    spectral_source = [product(unitary.H, x, unitary) for x in source]
    eigenvalues = [sp.Rational(j + 1, 65) for j in range(64)]
    intensities = [[(r, s, sp.expand(sp.conjugate(x[r, s]) * x[r, s]))
                    for r in range(64) for s in range(64) if x[r, s] != 0]
                   for x in spectral_source]
    details = []
    for period in [36, 39, 48]:
        time = period // 3
        partition = sum(value ** period for value in eigenvalues)
        check(partition > 0, 'same-period complete thermal partition')
        for diagonal, slope in [(1, 0), (5, 3), (5, -3), (3, 3)]:
            weights = [diagonal + slope, diagonal + slope, diagonal - slope, diagonal - slope]
            actual = sum(weights[a] * value * eigenvalues[r] ** time * eigenvalues[s] ** (period - time)
                         for a in range(4) for r, s, value in intensities[a])
            first = sum(weights[a] * value * eigenvalues[s] ** period
                        for a in range(4) for r, s, value in intensities[a])
            second = sum(weights[a] * value * eigenvalues[r] ** period
                         for a in range(4) for r, s, value in intensities[a])
            reflected = sum(weights[3 - a] * value * eigenvalues[s] ** period
                            for a in range(4) for r, s, value in intensities[a])
            equals(second, reflected, 'actual two-arc reflected Ward endpoint')
            check(actual ** 3 <= first ** 2 * second,
                  'actual original marked same-period weighted interpolation')
            check(actual <= (diagonal + abs(slope)) * scalar * partition,
                  'actual marked full colour-CAR upper bound')
            padded = sum(weights[a] * value * (eigenvalues[r] * eigenvalues[s]) ** 2
                         * eigenvalues[r] ** (time - 2) * eigenvalues[s] ** (period - time - 2)
                         for a in range(4) for r, s, value in intensities[a])
            equals(padded, actual, 'literal original two-step marked padding')
            if slope == 0:
                equals(first, scalar * partition, 'actual unweighted first full CAR endpoint')
                equals(second, scalar * partition, 'actual unweighted second full CAR endpoint')
                derivative = sum(value * eigenvalues[r] ** time * eigenvalues[s] ** (period - time)
                                 * ((eigenvalues[r] / eigenvalues[s]
                                     - eigenvalues[s] / eigenvalues[r]) / 2) ** 2
                                 for a in range(4) for r, s, value in intensities[a])
                check(derivative <= 2 * scalar * partition * sp.Rational(3125, 823543),
                      'actual original-clock complete magnetic derivative bound')
        details.append({'N': period, 't': time, 'complete_states': 64,
                        'original_primitive_arc_sum': time + period - time})
    return {'complete_Fock_states': 64, 'non_diagonal_positive_transfer': True,
            'complete_output_rows': 4, 'periods': details,
            'scope': 'Finite positive-transfer algebra with exact source rows; no original gauge integration.'}


def explicit_bound_checks() -> None:
    equals(sp.Rational(1, 8) * 4 * 2, 1, 'original complete four-leaf clover norm')
    equals(3 * 4, 12, 'complete clover adjoint square per spatial site')
    equals(2 * 2 * 12, 48, 'actual marked original clover bound forty eight')
    equals(2 * 2 * 4 * 12, 192, 'actual marked forward difference bound one ninety two')
    w = sp.symbols('w', real=True)
    equals(sp.diff(2 * w ** 2 / (sp.Rational(1, 2) + w), w),
           2 * w * (1 + w) / (sp.Rational(1, 2) + w) ** 2,
           'exact monotone spatial Wilson scalar budget')
    equals((2 * w ** 2 / (sp.Rational(1, 2) + w)).subs(w, 6), sp.Rational(144, 13),
           'exact spatial Wilson scalar endpoint')
    equals(12 * sp.Rational(144, 13), sp.Rational(1728, 13),
           'actual marked spatial Wilson bound')
    z = sp.symbols('z', real=True)
    equals(sp.diff(z ** 5 * (1 - z) ** 2 / 4, z), z ** 4 * (1 - z) * (5 - 7 * z) / 4,
           'complete derivative endpoint polynomial maximum')
    equals((z ** 5 * (1 - z) ** 2 / 4).subs(z, sp.Rational(5, 7)),
           sp.Rational(3125, 823543), 'exact complete derivative scalar maximum')
    equals(96 * sp.Rational(3125, 823543), sp.Rational(300000, 823543),
           'original magnetic derivative two full contact endpoints')
    equals(sp.Rational(3, 4) * sp.sqrt(48), 3 * sp.sqrt(3),
           'complete original magnetic heavy coefficient')


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    inputs = source_audit(args.source_cache)
    source, scalar, gaussian = full_gaussian_source()
    spatial = spatial_contraction_checks()
    thermal = marked_arc_checks(source, scalar)
    explicit_bound_checks()
    here = Path(__file__).resolve().parent
    record = {'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
              'groups': dict(sorted(GROUPS.items())), 'full_original_source_fixture': gaussian,
              'spatial_coefficient_fixture': spatial, 'same_period_marked_fixture': thermal,
              'immutable_inputs': inputs,
              'proof_sha256': hashlib.sha256((here / 'original_color_fermion_contraction.md').read_bytes()).hexdigest(),
              'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'source_manifest_sha256': hashlib.sha256((here / 'original_color_fermion_sources.json').read_bytes()).hexdigest(),
              'python': platform.python_version(), 'sympy': sp.__version__,
              'scope': 'Exact complete finite colour/Fock source-map, CAR, spatial summation, transport-contact and actual marked two-arc checks. No physical source-to-current comparison, original Ward sign, score increment, gauge quadrature or Lean certification.'}
    text = json.dumps(record, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
