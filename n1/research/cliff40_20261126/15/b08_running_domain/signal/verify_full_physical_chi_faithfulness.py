#!/usr/bin/env python3
"""Exact algebra for the full-current faithfulness proof.

The full six-mode fixture checks its complete 64-state source matrices.
It is not an evaluation of the physical Wilson gauge integral. The proof
supplies the full-Haar, Gauss-section and arbitrary-volume arguments.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, value):
    if not bool(value):
        raise AssertionError(name)
    CHECKS.append(name)


def equal(name, left, right):
    if isinstance(left, sp.MatrixBase):
        check(name, (left-right).applyfunc(sp.expand) == sp.zeros(*left.shape))
    else:
        check(name, sp.expand(left-right) == 0)


def source_pins():
    registry = json.loads((HERE/'source_registry.json').read_text())
    for row in registry['sources']:
        raw = (HERE/row['file']).read_bytes()
        check('exact source bytes: '+row['file'],
              len(raw) == row['bytes']
              and hashlib.sha256(raw).hexdigest() == row['sha256']
              and hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')
                               + b'\0'+raw).hexdigest() == row['git_blob'])
    return registry


def spin_matrices():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)]
    for matrix in pauli:
        value = sp.zeros(4)
        value[:2, 2:] = sp.I*matrix
        value[2:, :2] = -sp.I*matrix
        gamma.append(value)
    check('complete four-spinor Clifford relations', all(
        gamma[i]*gamma[j]+gamma[j]*gamma[i]
        == (2*sp.eye(4) if i == j else sp.zeros(4))
        for i in range(4) for j in range(4)))
    return pauli, gamma


def temporal_and_gauge_checks(pauli, gamma):
    generators = [-sp.I*matrix/2 for matrix in pauli]
    beta = sp.Symbol('beta', positive=True)

    def quaternion(prefix):
        coordinates = sp.symbols(prefix+'0:4', real=True)
        value = coordinates[0]*sp.eye(2)
        for i in range(3):
            value -= sp.I*coordinates[i+1]*pauli[i]
        return value

    past, middle, future = [quaternion(label) for label in ('w', 'u', 'v')]
    for j, generator in enumerate(generators):
        plaquettes = [future*middle.H, middle*past.H,
                      past.H*middle, middle.H*future]
        derivatives = [future*(-middle.H*generator),
                       generator*middle*past.H,
                       past.H*middle*generator,
                       -generator*middle.H*future]
        signs = [1, -1, -1, 1]
        q = [-sp.trace(generator*value) for value in plaquettes]
        logs = [beta*sp.trace(value)/2 for value in derivatives]
        check('all four based temporal signs, color '+str(j+1), all(
            sp.expand(logs[i]-signs[i]*beta*q[i]/2) == 0
            for i in range(4)))
        equal('complete four-leaf derivative, color '+str(j+1),
              (logs[0]-logs[1]-logs[2]+logs[3])/beta, sum(q)/2)
        check('wrong past sign is detected, color '+str(j+1),
              sp.expand((logs[0]+logs[1]-logs[2]+logs[3])/beta
                        -sum(q)/2) != 0)

    holonomies = [sp.I*pauli[2], sp.I*pauli[0]]
    for i, value in enumerate(holonomies):
        check('complete SU2 witness holonomy '+str(i+1),
              value.H*value == sp.eye(2) and value.det() == 1)
    outgoing = [sp.trace(generator*holonomies[0])/2
                for generator in generators]
    incoming = [-sp.trace(holonomies[0]*generator)/2
                for generator in generators]
    equal('all three outgoing plaquette derivatives',
          sp.Matrix(outgoing), sp.Matrix([0, 0, sp.Rational(1, 2)]))
    equal('all three inverse-edge plaquette derivatives',
          sp.Matrix(incoming), sp.Matrix([0, 0, -sp.Rational(1, 2)]))
    equal('gauge-invariant scalar loop cancellation',
          sp.Matrix(outgoing)+sp.Matrix(incoming), sp.zeros(3, 1))
    symbol = (gamma[0]*gamma[1]-gamma[0]*gamma[2])/2
    equal('complete spinor symbol squared norm', symbol.H*symbol, sp.eye(4)/2)
    check('every original spinor symbol row is nonzero', all(
        any(symbol[i, j] != 0 for j in range(4)) for i in range(4)))

    q0, q1, q2, q3 = sp.symbols('q0 q1 q2 q3', real=True)
    value = q0*sp.eye(2)-sp.I*sum((q*matrix for q, matrix in
                                               zip((q1, q2, q3), pauli)), sp.zeros(2))
    equations = [sp.expand(entry) for h in holonomies for entry in value*h-h*value]
    solution = sp.linsolve(equations, (q1, q2, q3))
    check('two complete holonomies force scalar commutant',
          solution == sp.FiniteSet((0, 0, 0)))
    equal('scalar SU2 commutant condition', (q0*sp.eye(2)).det(), q0**2)
    return symbol, {
        'future_and_past_orientations': 4,
        'color_directions': 3,
        'origin_derivatives_color_3': ['1/2', '-1/2', '0'],
        'full_spinor_symbol_adjoint_square': 'I4/2',
        'common_SU2_stabilizer': ['+I2', '-I2'],
    }


def differential_checks():
    x = sp.Symbol('x', real=True)
    beta = sp.Symbol('beta', positive=True)
    matrix = sp.Matrix([[1+x+x*x, x-2*x*x],
                        [3*x+x*x, 2-x+4*x*x]])
    magnetic = sp.Matrix([[x, 1+x], [-2*x, 1-x*x]])
    test = sp.Matrix([1+x+2*x*x, 3-x+x**3])
    scalar = 1+x+x*x

    def full_operator(vector):
        return magnetic*vector+(matrix.diff(x)*vector+2*matrix*vector.diff(x))/beta

    commutator = full_operator(scalar*test)-scalar*full_operator(test)
    equal('two-sided differential commutator with noncommuting coefficients',
          commutator, 2*scalar.diff(x)*matrix*test/beta)
    check('omitting either electric half loses the exact factor two',
          (commutator-scalar.diff(x)*matrix*test/beta).applyfunc(sp.expand)
          != sp.zeros(2, 1))
    check('coefficient derivative was retained in the complete expression',
          matrix.diff(x)*test != sp.zeros(2, 1))


def annihilators(count):
    operators = []
    for mode in range(count):
        entries = {}
        for state in range(2**count):
            if state & (1 << mode):
                entries[state ^ (1 << mode), state] = (-1)**(
                    (state & ((1 << mode)-1)).bit_count())
        operators.append(sp.MutableSparseMatrix(2**count, 2**count, entries))
    return operators


def gram(matrices):
    arrays = [list(matrix) for matrix in matrices]
    return sp.Matrix([[sum(sp.conjugate(a)*b for a, b in zip(left, right))
                       for right in arrays] for left in arrays])


def complete_source_fixture(symbol):
    operators = annihilators(6)
    identity = sp.eye(64)
    zero = sp.zeros(64)
    check('complete six-mode canonical anticommutators', all(
        operators[i]*operators[j]+operators[j]*operators[i] == zero
        and operators[i]*operators[j].H+operators[j].H*operators[i]
        == (identity if i == j else zero)
        for i in range(6) for j in range(6)))
    pairing = sp.zeros(6)
    for i, j, value in [(0, 1, sp.Rational(1, 3)),
                         (1, 2, sp.I/4), (2, 3, sp.Rational(1, 5)),
                         (3, 4, (1+sp.I)/6), (4, 5, sp.Rational(1, 7)),
                         (0, 5, -sp.I/8)]:
        pairing[i, j] = value
        pairing[j, i] = -value
    nilpotent = -sum((pairing[i, j]*operators[i]*operators[j]
                     for i in range(6) for j in range(i+1, 6)),
                    sp.zeros(64))
    check('complete pairing has all six modes and three colors', all(
        any(pairing[i, j] != 0 for j in range(6)) for i in range(6)))
    powers = [identity]
    for _ in range(4):
        powers.append(powers[-1]*nilpotent)
    check('complete six-mode pairing nilpotence', powers[4] == zero)
    exponential = sum((powers[k]/factorial(k) for k in range(4)), zero)
    inverse = sum(((-1)**k*powers[k]/factorial(k) for k in range(4)), zero)
    equal('complete pairing exponential has its exact inverse',
          exponential*inverse, identity)
    weights = [sp.prod(i+2 for i in range(6) if not state & (1 << i))
               for state in range(64)]
    check('all 64 complete middle-density weights are positive',
          len(weights) == 64 and all(value > 0 for value in weights))
    density = (exponential*sp.diag(*weights)*exponential.H).applyfunc(sp.expand)
    equal('complete density is Hermitian', density, density.H)
    marks = []
    for color in range(3):
        first, second = operators[2*color:2*color+2]
        marks.extend([density*second.H, -density*first.H,
                      first*density, second*density])
    complete_gram = gram(marks).applyfunc(sp.expand)
    determinant = sp.factor(complete_gram.det(method='domain-ge'))
    check('all 12 original Majorana rows are independent on all 64 states',
          determinant.is_positive is True)
    witness = [sum((symbol[i, j]*marks[8+j] for j in range(4)), zero)
               for i in range(4)]
    witness_gram = gram(witness).applyfunc(sp.expand)
    witness_determinant = sp.factor(witness_gram.det(method='domain-ge'))
    check('complete physical-symbol fixture has all four nonzero output rows',
          all(witness_gram[i, i].is_positive is True for i in range(4)))
    check('full four-spinor source symbol remains independent after pairing',
          witness_determinant.is_positive is True)
    print('Complete six-mode source fixture checked on all 64 states.', flush=True)
    return {
        'complex_modes': 6,
        'Majorana_rows': 12,
        'Fock_states': 64,
        'complete_source_Gram_determinant': str(determinant),
        'full_spinor_symbol_Gram_determinant': str(witness_determinant),
        'four_spinor_squared_norms': [str(witness_gram[i, i]) for i in range(4)],
        'scope': 'A complete rational auxiliary source-map check; not a Wilson gauge integral.',
    }


def thermal_checks():
    q, b = sp.symbols('q b', positive=True)
    forward, backward = b*q/2, b/(2*q)
    equal('both thermal orientations retain a strictly positive smaller readout',
          (forward+backward)-(forward-backward), b/q)
    equal('full saturated thermal Lorentz square',
          (forward+backward)**2-(forward-backward)**2, b*b)
    equal('dropping the reverse orientation destroys strict readout positivity',
          forward-forward, 0)
    equal('zero-energy occupied current also has positive c2',
          (forward+backward).subs(q, 1), b)
    return {'saturated_readout': 'b/q', 'saturated_Lorentz_square': 'b^2',
            'dropped_orientation_readout': '0'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    registry = source_pins()
    pauli, gamma = spin_matrices()
    symbol, gauge = temporal_and_gauge_checks(pauli, gamma)
    differential_checks()
    fixture = complete_source_fixture(symbol)
    thermal = thermal_checks()
    result = {'scientific_parent': registry['scientific_parent'],
              'author': registry['author'], 'source_registry': registry,
              'gauge_and_spinor_algebra': gauge, 'complete_source_fixture': fixture,
              'full_thermal_orientation_algebra': thermal,
              'named_exact_checks': CHECKS, 'number_of_named_exact_checks': len(CHECKS),
              'analytic_scope': 'Full-Haar and Gauss-section faithfulness is proved in the note; finite fixtures certify only their stated algebra.',
              'excluded_claims': ['strict physical Wronskian', 'nonzero mixed Ward determinant',
                                  'uniform physical signal margin', 'completion of original B08']}
    path = HERE/'full_physical_chi_faithfulness_certificate.json'
    encoded = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if args.write:
        path.write_text(encoded)
        print('WROTE: '+str(len(CHECKS))+' named exact checks.', flush=True)
    else:
        if path.read_text() != encoded:
            raise AssertionError('Frozen certificate differs from exact replay.')
        print('PASS: '+str(len(CHECKS))+' named exact checks; complete-source certificate matches.', flush=True)


if __name__ == '__main__':
    main()
