#!/usr/bin/env python3
"""Exact original-link and full-density diagnostic; no physical-gauge quadrature."""
from __future__ import annotations

import argparse
from collections import Counter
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


def clean(matrix: sp.MatrixBase) -> sp.MatrixBase:
    return matrix.applyfunc(sp.expand)


def equals(left: object, right: object, group: str) -> None:
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        check(all(sp.simplify(x) == 0 for x in sp.Matrix(left) - sp.Matrix(right)), group)
    else:
        check(sp.simplify(left - right) == 0, group)


def norm_square(matrix: sp.MatrixBase) -> sp.Expr:
    return sp.simplify(sum((sp.conjugate(x) * x for x in matrix), sp.S.Zero))


def source_audit(cache: Path) -> list[dict[str, object]]:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'native_source_polarization_sources.json').read_text())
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


def annihilator(mode: int) -> sp.SparseMatrix:
    entries = {}
    for source in range(64):
        if source & (1 << mode):
            entries[source ^ (1 << mode), source] = (-1) ** (
                (source & ((1 << mode) - 1)).bit_count())
    return sp.SparseMatrix(64, 64, entries)


def original_links() -> tuple[sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix, list[sp.Matrix], sp.Matrix]:
    imaginary, root = sp.I, sp.sqrt(3)
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -imaginary], [imaginary, 0]]),
             sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    generators = [-imaginary * sigma / 2 for sigma in pauli]
    links = [(root * sp.eye(2) - imaginary * sigma) / 2 for sigma in pauli[:2]] + [sp.eye(2)]
    rotations = []
    for link in links:
        equals(link.H * link, sp.eye(2), 'original fundamental link unitarity')
        equals(link.det(), 1, 'original fundamental link determinant')
        rotations.append(clean(sp.Matrix(3, 3, lambda a, b:
            -2 * sp.trace(generators[a] * link * generators[b] * link.H))))
    for rotation in rotations:
        equals(rotation.T * rotation, sp.eye(3), 'complete real adjoint rotation')
    check(links[0] * links[1] != links[1] * links[0], 'actual original background is noncommuting')
    clovers = []
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        left, right = links[i], links[j]
        leaves = [left * right * left.H * right.H, right * left.H * right.H * left,
                  left.H * right.H * left * right, right.H * left * right * left.H]
        for leaf in leaves:
            equals(leaf.H * leaf, sp.eye(2), 'all original clover leaves remain unitary')
        clovers.append(clean(sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8))
    equals(sp.trace(links[0] * links[1] * links[0].H * links[1].H) / 2,
           sp.Rational(7, 8), 'exact original plaquette trace')
    equals(clovers[0], -3 * imaginary * pauli[2] / 8, 'complete four-leaf magnetic clover')
    equals(clovers[1], sp.zeros(2), 'complete thirteen clover vanishes')
    equals(clovers[2], sp.zeros(2), 'complete twentythree clover vanishes')
    colour = clean(sp.Matrix([imaginary * sp.trace(sigma * clovers[0]) for sigma in pauli]))
    equals(colour, sp.Matrix([0, 0, sp.Rational(3, 4)]), 'original adjoint curvature coefficients')

    number3 = sp.eye(3) / 2 + sum((sp.eye(3) - (rotation + rotation.T) / 2
                                  for rotation in rotations), sp.zeros(3))
    number = sp.kronecker_product(number3, sp.eye(2))
    pairing = clean(sum((imaginary * sp.kronecker_product(rotation - rotation.T, epsilon * pauli[i]) / 2
                         for i, rotation in enumerate(rotations)), sp.zeros(6)))
    equals(number, sp.diag(1, 1, 1, 1, sp.Rational(3, 2), sp.Rational(3, 2)),
           'original negative-endpoint zero-momentum number block')
    equals(pairing.T, -pairing, 'complete original pairing antisymmetry')
    square = clean(pairing.H * pairing)
    equals(square * (square - 3 * sp.eye(6) / 2), sp.zeros(6), 'complete pairing singular-value polynomial')
    equals(sp.trace(square), 6, 'complete pairing singular-value trace')
    equals((number - sp.eye(6)) * square, 3 * (number - sp.eye(6)) / 2,
           'full flat-mode kernel lies in the number eigenvalue one')
    kernel = pairing.nullspace()
    equals(len(kernel), 2, 'exact number of retained flat canonical modes')
    kernel_basis = sp.Matrix.hstack(*(vector / sp.sqrt((vector.H * vector)[0]) for vector in kernel))
    equals(kernel_basis.H * kernel_basis, sp.eye(2), 'complete orthonormal flat-mode coefficients')
    equals(pairing * kernel_basis, sp.zeros(6, 2), 'full pairing annihilates both flat coefficients')
    equals(number * kernel_basis, kernel_basis, 'full number matrix fixes both flat coefficients')
    equals(sp.kronecker_product(colour.T, sp.eye(2)) * kernel_basis, sp.zeros(2),
           'actual color-fermion clover contraction annihilates flat coefficients')

    adjoint_generator = clean(sp.Matrix(3, 3, lambda a, b:
        -2 * sp.trace(generators[a] * (generators[0] * generators[b] - generators[b] * generators[0]))))
    rotation_derivative = clean(adjoint_generator * rotations[0])
    number_derivative = -sp.kronecker_product(rotation_derivative + rotation_derivative.T, sp.eye(2)) / 2
    pairing_derivative = imaginary * sp.kronecker_product(rotation_derivative - rotation_derivative.T,
                                                         epsilon * pauli[0]) / 2
    equals(number_derivative, sp.diag(0, 0, root / 2, root / 2, root / 2, root / 2),
           'literal uniform original left-link derivative of number matrix')
    equals(pairing_derivative, imaginary * sp.kronecker_product(adjoint_generator, epsilon * pauli[0]) / 2,
           'literal uniform original left-link derivative of pairing')
    equals(kernel_basis.H * number_derivative.H * number_derivative * kernel_basis, 3 * sp.eye(2) / 8,
           'number derivative couples every flat direction')
    equals(kernel_basis.H * pairing_derivative.H * pairing_derivative * kernel_basis, sp.eye(2) / 8,
           'pairing derivative couples every flat direction')
    annihilation_coefficients = -kernel_basis.H * number.inv() * number_derivative * number.inv()
    creation_coefficients = (kernel_basis.H * number.inv() * number_derivative * number.inv() * pairing.H
                             - kernel_basis.H * number.inv() * pairing_derivative.H)
    equals(annihilation_coefficients * annihilation_coefficients.H, 3 * sp.eye(2) / 8,
           'full conjugation derivative annihilation coefficient square')
    equals(creation_coefficients * creation_coefficients.H, sp.eye(2) / 32,
           'full conjugation derivative creator coefficient square')
    equals(annihilation_coefficients * creation_coefficients.T
           + creation_coefficients * annihilation_coefficients.T, sp.zeros(2),
           'complete derivative anomalous coefficient anticommutator')
    return number, pairing, number_derivative, pairing_derivative, kernel_basis, pauli, epsilon


def full_density(number: sp.Matrix, pairing: sp.Matrix, number_derivative: sp.Matrix,
                 pairing_derivative: sp.Matrix, kernel_basis: sp.Matrix,
                 pauli: list[sp.Matrix], epsilon: sp.Matrix) -> dict[str, object]:
    identity = sp.SparseMatrix(sp.eye(64))
    zero = sp.SparseMatrix(64, 64, {})
    canonical = [annihilator(j) for j in range(6)]
    for i in range(6):
        for j in range(6):
            equals(canonical[i] * canonical[j].H + canonical[j].H * canonical[i],
                   identity if i == j else zero, 'every full six-mode canonical contact')
    quadratic = clean(sum((-pairing[i, j] * canonical[i] * canonical[j]
                            for i in range(6) for j in range(i + 1, 6)), zero.copy()))
    quadratic_derivative = clean(sum((-pairing_derivative[i, j] * canonical[i] * canonical[j]
                                       for i in range(6) for j in range(i + 1, 6)), zero.copy()))
    equals(quadratic ** 3, zero, 'exact full Gaussian exponential terminates')
    gaussian = clean(identity + quadratic + quadratic ** 2 / 2)
    gaussian_inverse = clean(identity - quadratic + quadratic ** 2 / 2)
    equals(gaussian * gaussian_inverse, identity, 'complete Gaussian inverse')
    entries, differentiated_entries = {}, {}
    for state in range(64):
        entry = sp.prod(number[j, j] for j in range(6) if not (state & (1 << j)))
        entries[state, state] = entry
        differentiated_entries[state, state] = entry * sum(
            number_derivative[j, j] / number[j, j] for j in range(6) if not (state & (1 << j)))
    number_density = sp.SparseMatrix(64, 64, entries)
    derivative_number_density = sp.SparseMatrix(64, 64, differentiated_entries)
    check(all(value > 0 for value in entries.values()), 'all complete occupation weights are positive')
    density = clean(gaussian * number_density * gaussian.H)
    density_inverse = clean(gaussian_inverse.H * number_density.inv() * gaussian_inverse)
    equals(density_inverse * density, identity, 'complete full-density inverse')
    equals(density.H, density, 'complete full-density selfadjointness')
    gaussian_derivative = clean(gaussian * quadratic_derivative)
    density_derivative = clean(gaussian_derivative * number_density * gaussian.H
                              + gaussian * derivative_number_density * gaussian.H
                              + gaussian * number_density * gaussian_derivative.H)
    equals(density_derivative.H, density_derivative, 'complete differentiated density selfadjointness')
    flat_rows = [clean(sum((sp.conjugate(kernel_basis[j, i]) * canonical[j] for j in range(6)), zero.copy()))
                 for i in range(2)]
    derivative_rows = []
    annihilation_coefficients = -kernel_basis.H * number.inv() * number_derivative * number.inv()
    creation_coefficients = (kernel_basis.H * number.inv() * number_derivative * number.inv() * pairing.H
                             - kernel_basis.H * number.inv() * pairing_derivative.H)
    for i, row in enumerate(flat_rows):
        equals(density * row, row * density, 'complete Gaussian retains a flat canonical mode')
        equals(density * row.H, row.H * density, 'complete Gaussian retains opposite flat coherent order')
        literal = clean(density_inverse * (row * density_derivative - density_derivative * row))
        calculated = clean(sum((annihilation_coefficients[i, j] * canonical[j]
                                + creation_coefficients[i, j] * canonical[j].H for j in range(6)), zero.copy()))
        equals(literal, calculated, 'literal full-density derivative commutator equals full canonical row')
        check(literal != zero, 'actual full density derivative does not preserve flat-mode decoupling')
        equals(norm_square(density_derivative * row - row * density_derivative), sp.Rational(25285, 128),
               'complete sixty-four-state density derivative Hilbert-Schmidt diagnostic')
        derivative_rows.append(calculated)
    for i in range(2):
        for j in range(2):
            equals(flat_rows[i] * flat_rows[j].H + flat_rows[j].H * flat_rows[i],
                   identity if i == j else zero, 'retained flat rows are complete canonical modes')
            equals(derivative_rows[i] * derivative_rows[j].H + derivative_rows[j].H * derivative_rows[i],
                   sp.Rational(13, 32) * identity if i == j else zero,
                   'exact full-CAR derivative norm and all cross contacts')
            equals(derivative_rows[i] * derivative_rows[j] + derivative_rows[j] * derivative_rows[i], zero,
                   'complete derivative rows retain their anomalous contacts')
    equals(4 * sp.Rational(13, 32), sp.Rational(13, 8), 'original incoming-plus uniform derivative factor')

    gamma0 = sp.diag(1, 1, -1, -1)
    magnetic_clifford = sp.diag(sp.I * pauli[2], sp.I * pauli[2])
    phase = sp.SparseMatrix(64, 64, {(state, state): sp.I ** state.bit_count() for state in range(64)})
    reflected_density = clean(gaussian_inverse * number_density * gaussian_inverse.H)
    equals(phase * reflected_density * phase.H, density, 'inherited native complete Gaussian parity law')
    equals(phase ** 2, sp.diag(*[(-1) ** state.bit_count() for state in range(64)]),
           'inherited parity square on every Fock state')
    for colour in range(3):
        original = [clean(sum((epsilon[a, b] * density * canonical[2 * colour + b].H
                               for b in range(2)), zero.copy())) for a in range(2)]
        original += [clean(canonical[2 * colour + a] * density) for a in range(2)]
        reflected = [clean(sum((epsilon[a, b] * reflected_density * canonical[2 * colour + b].H
                                for b in range(2)), zero.copy())) for a in range(2)]
        reflected += [clean(canonical[2 * colour + a] * reflected_density) for a in range(2)]
        for a in range(4):
            equals(phase * reflected[a] * phase.H, sp.I * gamma0[a, a] * original[a],
                   'both full native coherent orders retain parity')
        if colour == 2:
            magnetic = [clean(sp.Rational(3, 4) * sum((magnetic_clifford[a, b] * original[b]
                                                       for b in range(4)), zero.copy())) for a in range(4)]
            for a in range(4):
                for row in flat_rows:
                    equals(magnetic[a] * row + row * magnetic[a], zero,
                           'actual full-density magnetic source has no flat annihilator coefficient')
                    equals(magnetic[a] * row.H + row.H * magnetic[a], zero,
                           'actual full-density magnetic source has no flat creator coefficient')
    return {'canonical_modes_checked': 6, 'all_fock_states_retained': 64,
            'exact_flat_modes': 2, 'full_density_derivative_hilbert_schmidt_square': '25285/128',
            'normalized_derivative_operator_norm_square': '13/32',
            'original_incoming_plus_uniform_derivative_square': '13/8',
            'scope': 'Exact original-link background and complete canonical block. No interacting physical transfer gap or Ward sign is inferred.'}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    sources = source_audit(args.source_cache)
    fixture = full_density(*original_links())
    here = Path(__file__).resolve().parent
    artifacts = []
    for name in ['native_source_polarization.md', 'verify_native_source_polarization.py',
                 'native_source_polarization_sources.json']:
        data = (here / name).read_bytes()
        artifacts.append({'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
    result = {'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
              'groups': dict(sorted(GROUPS.items())), 'fixture': fixture,
              'python': platform.python_version(), 'sympy': sp.__version__,
              'artifacts': artifacts, 'immutable_sources': sources,
              'scope': 'Exact native link/source/density algebra and source audits. The all-period background calculation is analytic; no physical integrated polarization bound is claimed.'}
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'exact_assertions': result['exact_assertions'],
                      'receipt': str(args.output), 'groups': result['groups']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
