#!/usr/bin/env python3
"""Exact finite checks of W4, using only integers and rational arithmetic.

The number field is Q(sqrt(3), i). No floating-point evaluation occurs.
The thermal lattice has side six before one ratio-three step and side two
after it: all 1296 fine momenta, all 16 coarse momenta, all 81 aliases per
coarse momentum, four spinors and the complete three-colour identity.
This checks finite algebra, not interacting or spatial analytic estimates.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def f(value=0):
    if isinstance(value, tuple):
        return value
    return (Fraction(value), Fraction(0), Fraction(0), Fraction(0))


ZERO = f(0)
ONE = f(1)
I = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
SQRT3 = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


@lru_cache(maxsize=100000)
def mul(x, y):
    if x == ZERO or y == ZERO:
        return ZERO
    if x == ONE:
        return y
    if y == ONE:
        return x
    a, b, c, d = x
    e, g, h, j = y
    return (a*e + 3*b*g - c*h - 3*d*j,
            a*g + b*e - c*j - d*h,
            a*h + 3*b*j + c*e + 3*d*g,
            a*j + b*h + c*g + d*e)


def conj(x):
    return x[0], x[1], -x[2], -x[3]


@lru_cache(maxsize=50000)
def inv(x):
    assert x != ZERO
    modulus = mul(x, conj(x))
    assert modulus[2:] == (0, 0)
    denominator = modulus[0]**2 - 3*modulus[1]**2
    assert denominator
    return mul(conj(x), (modulus[0]/denominator,
                         -modulus[1]/denominator, Fraction(0), Fraction(0)))


def nonnegative(x):
    assert x[2:] == (0, 0)
    a, b = x[:2]
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    if a >= 0:
        return a*a >= 3*b*b
    return 3*b*b >= a*a


def eye(n):
    return tuple(tuple(ONE if i == j else ZERO for j in range(n)) for i in range(n))


def scale(x, m):
    return tuple(tuple(mul(x, a) for a in row) for row in m)


def plus(m, n):
    return tuple(tuple(add(a, b) for a, b in zip(r, s)) for r, s in zip(m, n))


def minus(m, n):
    return tuple(tuple(sub(a, b) for a, b in zip(r, s)) for r, s in zip(m, n))


def mm(m, n):
    out = []
    for row in m:
        result = []
        for j in range(len(n[0])):
            v = ZERO
            for k, a in enumerate(row):
                if a != ZERO and n[k][j] != ZERO:
                    v = add(v, mul(a, n[k][j]))
            result.append(v)
        out.append(tuple(result))
    return tuple(out)


def transpose(m):
    return tuple(zip(*m))


def matrix_inverse(m):
    """Generic exact elimination, independent of the Clifford inverse."""
    n = len(m)
    work = [list(row) + list(ident) for row, ident in zip(m, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if work[i][j] != ZERO)
        work[j], work[pivot] = work[pivot], work[j]
        divisor = inv(work[j][j])
        work[j] = [mul(divisor, x) for x in work[j]]
        for i in range(n):
            if i == j or work[i][j] == ZERO:
                continue
            coefficient = work[i][j]
            work[i] = [sub(x, mul(coefficient, y)) for x, y in zip(work[i], work[j])]
    assert tuple(tuple(row[:n]) for row in work) == eye(n)
    result = tuple(tuple(row[n:]) for row in work)
    assert mm(m, result) == eye(n) and mm(result, m) == eye(n)
    return result


def kron(m, n):
    return tuple(tuple(mul(m[i][j], n[k][l])
                       for j in range(len(m[0])) for l in range(len(n[0])))
                 for i in range(len(m)) for k in range(len(n)))


ID = eye(4)
MAT_ZERO = scale(ZERO, ID)
SIGMA1 = ((ZERO, ONE), (ONE, ZERO))
SIGMA2 = ((ZERO, neg(I)), (I, ZERO))
SIGMA3 = ((ONE, ZERO), (ZERO, neg(ONE)))
GAMMA = (kron(SIGMA3, eye(2)),
         scale(f(-1), kron(SIGMA2, SIGMA1)),
         scale(f(-1), kron(SIGMA2, SIGMA2)),
         scale(f(-1), kron(SIGMA2, SIGMA3)))
GAMMA5 = scale(f(-1), kron(SIGMA1, eye(2)))
CHARGE = kron(SIGMA1, scale(I, SIGMA2))

ROOT12 = (Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0))
PHASES = [ONE]
for _ in range(11):
    PHASES.append(mul(PHASES[-1], ROOT12))
assert mul(PHASES[-1], ROOT12) == ONE
COS = tuple(mul(f(Fraction(1, 2)), add(x, conj(x))) for x in PHASES)
SIN = tuple(mul(neg(mul(f(Fraction(1, 2)), I)), sub(x, conj(x))) for x in PHASES)


def dirac_data(momentum, mass):
    """All four spinor indices; colour is the full identity at U=1."""
    wilson = ZERO
    sin_square = ZERO
    vector = MAT_ZERO
    weight_amplitude = ONE
    for axis, r in enumerate(momentum):
        wilson = add(wilson, sub(ONE, COS[r]))
        sin_square = add(sin_square, mul(SIN[r], SIN[r]))
        vector = plus(vector, scale(mul(I, SIN[r]), GAMMA[axis]))
        weight_amplitude = mul(weight_amplitude,
                               mul(f(Fraction(1, 3)), add(ONE, mul(f(2), COS[r]))))
    scalar = add(f(mass), wilson)
    denominator = add(mul(scalar, scalar), sin_square)
    assert denominator != ZERO and nonnegative(denominator)
    operator = plus(scale(scalar, ID), vector)
    covariance = scale(inv(denominator), minus(scale(scalar, ID), vector))
    assert mm(operator, covariance) == ID
    assert mm(covariance, operator) == ID
    weight = mul(weight_amplitude, weight_amplitude)
    assert nonnegative(weight)
    return operator, covariance, weight_amplitude, weight, wilson, sin_square


def encode_number(x):
    return [str(y.numerator) if y.denominator == 1 else f'{y.numerator}/{y.denominator}'
            for y in x]


def encode_matrix(m):
    return [[encode_number(x) for x in row] for row in m]


def spin_checks():
    count = 0
    for i in range(4):
        for j in range(4):
            assert plus(mm(GAMMA[i], GAMMA[j]), mm(GAMMA[j], GAMMA[i])) == scale(f(2 if i == j else 0), ID)
            count += 1
        assert plus(mm(GAMMA5, GAMMA[i]), mm(GAMMA[i], GAMMA5)) == MAT_ZERO
        count += 1
    assert mm(GAMMA5, GAMMA5) == ID
    assert transpose(CHARGE) == scale(f(-1), CHARGE)
    return count + 2


def thermal_schur_checks():
    rows = []
    counts = {'coarse_momentum_mass_cases': 0, 'fine_momentum_mass_cases': 0,
              'fine_inverse_matrix_identities': 0, 'full_alias_schur_equations': 0,
              'coarse_schur_covariance_matches': 0, 'full_axial_matrix_identities': 0,
              'full_majorana_fourier_identities': 0, 'alias_weight_sum_identities': 0}
    all_outputs = {}
    for mass in (Fraction(-1, 128), Fraction(0), Fraction(1, 128)):
        for base in itertools.product((1, 3), (0, 2), (0, 2), (0, 2)):
            coarse = tuple(3*x % 12 for x in base)
            aliases = [tuple((base[nu] + 4*ell[nu]) % 12 for nu in range(4))
                       for ell in itertools.product(range(3), repeat=4)]
            assert len(set(aliases)) == 81
            data = [dirac_data(p, mass) for p in aliases]
            weighted = MAT_ZERO
            weights = ZERO
            for operator, covariance, amplitude, weight, wilson, sin_square in data:
                weighted = plus(weighted, scale(weight, covariance))
                weights = add(weights, weight)
            assert weights == ONE
            counts['alias_weight_sum_identities'] += 1
            # Direct covariance output, inverted by generic exact elimination.
            output_covariance = scale(f(Fraction(1, 3)), plus(ID, weighted))
            output_operator = matrix_inverse(output_covariance)
            # Independently solve all fine-block equations M F = Q^T.
            inverse_rank_update = matrix_inverse(plus(ID, weighted))
            columns = [mm(scale(amplitude, covariance), inverse_rank_update)
                       for _, covariance, amplitude, _, _, _ in data]
            complete_QF = MAT_ZERO
            for row, column in zip(data, columns):
                complete_QF = plus(complete_QF, scale(row[2], column))
            for row, column in zip(data, columns):
                assert plus(mm(row[0], column), scale(row[2], complete_QF)) == scale(row[2], ID)
                counts['full_alias_schur_equations'] += 1
            direct_schur = scale(f(3), minus(ID, complete_QF))
            assert direct_schur == output_operator
            # Keep the complete adjoint-colour identity, all 12 output indices.
            colour_operator = kron(eye(3), output_operator)
            colour_covariance = kron(eye(3), output_covariance)
            assert mm(colour_operator, colour_covariance) == eye(12)
            counts['coarse_schur_covariance_matches'] += 1
            counts['fine_momentum_mass_cases'] += len(data)
            counts['fine_inverse_matrix_identities'] += 2*len(data)
            counts['coarse_momentum_mass_cases'] += 1
            all_outputs[mass, coarse] = output_operator
            axial_scalar = None
            if mass == 0:
                total_axial = ZERO
                for _, _, _, weight, wilson, sin_square in data:
                    denominator = add(mul(wilson, wilson), sin_square)
                    quotient = mul(mul(f(2), wilson), inv(denominator))
                    assert nonnegative(quotient) and nonnegative(sub(ONE, quotient))
                    total_axial = add(total_axial, mul(weight, quotient))
                axial_scalar = sub(total_axial, ONE)
                assert nonnegative(neg(axial_scalar)) and nonnegative(add(ONE, axial_scalar))
                left = minus(plus(mm(output_operator, GAMMA5), mm(GAMMA5, output_operator)),
                             mm(mm(output_operator, GAMMA5), output_operator))
                right = scale(mul(f(Fraction(1, 3)), axial_scalar),
                              mm(mm(output_operator, GAMMA5), output_operator))
                assert left == right
                counts['full_axial_matrix_identities'] += 1
            rows.append({'bare_mass': str(mass), 'coarse_phase_numerators_over_6': list(coarse),
                         'complete_alias_count': 81,
                         'dirac_operator': encode_matrix(output_operator),
                         'covariance': encode_matrix(output_covariance),
                         'axial_defect_scalar_before_factor_one_third':
                             encode_number(axial_scalar) if axial_scalar is not None else None})
    for (mass, coarse), operator in all_outputs.items():
        opposite = tuple(-x % 12 for x in coarse)
        assert transpose(mm(CHARGE, all_outputs[mass, opposite])) == scale(f(-1), mm(CHARGE, operator))
        counts['full_majorana_fourier_identities'] += 1
    assert counts['fine_momentum_mass_cases'] == 3888
    return counts, rows


def scalar_history_checks():
    rows = []
    for depth in range(1, 13):
        for precision in (Fraction(1, 2), Fraction(1), Fraction(2)):
            for terminal_scale_mass in (Fraction(-1, 128), Fraction(-1, 256), Fraction(0),
                                        Fraction(1, 256), Fraction(1, 128)):
                for initial_normalization in (Fraction(1, 2), Fraction(1), Fraction(2)):
                    initial_mass = terminal_scale_mass / 3**depth
                    mass, normalization, contact = initial_mass, initial_normalization, Fraction(0)
                    for step in range(depth):
                        normalization = precision**2 * normalization / (precision+mass)**2
                        mass = 3*precision*mass/(precision+mass)
                        contact = Fraction(1, 3)/precision + contact/3
                    denominator = 1 + Fraction(3**depth-1, 2)*initial_mass/precision
                    assert mass == 3**depth*initial_mass/denominator
                    assert normalization == initial_normalization/denominator**2
                    assert contact == Fraction(1, 2)/precision*(1-Fraction(1, 3**depth))
                    assert mass-3**depth*initial_mass == -3**depth*(3**depth-1)*initial_mass**2/(2*precision+(3**depth-1)*initial_mass)
                    fixed_contact = Fraction(1, 2)/precision
                    assert fixed_contact == Fraction(1, 3)/precision+fixed_contact/3
                    rows.append({'depth': depth, 'precision': str(precision),
                                 'input_mass': str(initial_mass),
                                 'input_kinetic_coefficient': str(initial_normalization),
                                 'output_mass': str(mass), 'output_kinetic_coefficient': str(normalization),
                                 'finite_contact': str(contact),
                                 'complete_covariance_contraction': str(Fraction(1, 3**depth))})
    return rows


def centred_composition_checks():
    rows = []
    digits = {0}
    total = 0
    for depth in range(1, 9):
        represented = [old+3**(depth-1)*digit for old in digits for digit in (-1, 0, 1)]
        assert len(represented) == 3**depth and len(set(represented)) == 3**depth
        digits = set(represented)
        half = (3**depth-1)//2
        assert digits == set(range(-half, half+1))
        # Tensoring this bijection in four directions retains all 3^(4j) sites.
        assert Fraction(1, 9)**depth == Fraction(1, (3**depth)**2)
        total += len(represented)
        rows.append({'depth': depth, 'one_dimensional_digit_cases': len(represented),
                     'four_dimensional_exact_product_cardinality': 3**(4*depth),
                     'four_dimensional_block_amplitude': str(Fraction(1, 9)**depth)})
    return total, rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    clifford_count = spin_checks()
    print('Exact Clifford and charge-conjugation algebra passed.', flush=True)
    histories = scalar_history_checks()
    digit_total, digit_rows = centred_composition_checks()
    assert Fraction(33, 128)*(1+Fraction(1, 576))*Fraction(192, 191) == Fraction(6347, 24448)
    assert Fraction(6347, 24448) < Fraction(1, 2)
    assert 8*Fraction(192, 191)**2 < 9
    assert 54*1024 == 55296 and 512*2 == 1024
    print('Exact complete mass histories and centred-block compositions passed.', flush=True)
    counts, thermal_rows = thermal_schur_checks()
    tables = {'field_basis': ['1', 'sqrt(3)', 'i', 'i*sqrt(3)'],
              'spinor_convention': 'All four note-15 spinor indices; tensor identity on all three adjoint colours.',
              'thermal_schur_cases': thermal_rows, 'scalar_histories': histories,
              'centred_compositions': digit_rows}
    raw = (json.dumps(tables, sort_keys=True, separators=(',', ':'))+'\n').encode()
    compressed = gzip.compress(raw, mtime=0)
    (args.output/'exact_tables.json.gz').write_bytes(compressed)
    receipt = {'status': 'passed_exact_finite_algebra',
               'arithmetic': 'Python standard library integers and fractions; Q(sqrt(3),i); no floating point.',
               'scope': 'Finite Fourier/Schur/axial/Majorana identities and scalar histories, not analytic uniformity or an interacting theorem.',
               'author': 'ChatGPT GPT-6 Astra Pro, /root; human operator Li Botao',
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'clifford_and_charge_identities': clifford_count,
               **counts,
               'scalar_history_cases': len(histories),
               'centred_digit_cases': digit_total,
               'largest_digit_depth': 8,
               'thermal_fine_shape': [6, 6, 6, 6], 'thermal_coarse_shape': [2, 2, 2, 2],
               'full_spinor_dimension': 4, 'full_adjoint_colour_dimension': 3,
               'explicit_mass_window_constant_checks': 4,
               'uncompressed_table_sha256': hashlib.sha256(raw).hexdigest(),
               'compressed_table_sha256': hashlib.sha256(compressed).hexdigest(),
               'compressed_table_bytes': len(compressed)}
    (args.output/'exact_certificate.json').write_text(json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    print(json.dumps(receipt, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
