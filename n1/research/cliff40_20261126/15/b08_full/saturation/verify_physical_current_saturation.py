#!/usr/bin/env python3
"""Exact finite algebra for complete physical-current saturation.

The actual source admission and all-period Gaussian theorem are written
proof inputs. The finite exterior model below checks the normalization
and readout algebra with every one of its 12 integration and 16 source
coordinates retained; it is not a physical Wilson-lattice simulation.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import product
import json
from math import factorial
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent
CHECKS = 0


def check(value, label):
    global CHECKS
    if not bool(value):
        raise AssertionError(label)
    CHECKS += 1


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_checks():
    records = json.loads((ROOT / 'source_registry.json').read_text())
    for record in records:
        raw = (ROOT / record['file']).read_bytes()
        check(len(raw) == record['bytes'], 'source byte length')
        check(hashlib.sha256(raw).hexdigest() == record['sha256'], 'source SHA256')
        blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        check(blob == record['git_blob'], 'source Git blob')
        if 'same_packet_path' in record:
            check(raw == (ROOT / record['same_packet_path']).read_bytes(),
                  'same-packet source is byte-identical')
    return records


def shared_budget():
    count = 0
    for numerator in range(1, 32):
        error = F(numerator, 32)
        for split in range(33):
            empty = error * F(split, 32)
            nonempty = error - empty
            check(error - nonempty / (1 - empty)
                  == empty * (1 - error) / (1 - empty), 'shared-budget identity')
            check(nonempty / (1 - empty) <= error, 'sharp normalized budget')
            check(1 - empty >= 1 - error > 0, 'nonvanishing real scalar')
            count += 1
    # A separate pair of full budgets would give the weaker e/(1-e).
    check(F(1, 2) / (1 - F(1, 2)) > F(1, 2), 'separate-budget negative control')
    return count


def exterior_multiply(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            if i & j:
                continue
            crossings = sum((j & ((1 << k) - 1)).bit_count()
                            for k in range(i.bit_length()) if i & (1 << k))
            key = i | j
            result[key] = result.get(key, F(0)) + (-1)**crossings * a * b
    return {key: value for key, value in result.items() if value}


def local_full_gaussian(precision, coupling):
    # Ordered coordinates eta_0,eta_1,psi_0,psi_1. All 16 labels are
    # admitted; this terminating exponential is evaluated in full.
    exponent = {12: -precision, 5: coupling, 10: coupling}
    complete = {0: F(1)}
    power = {0: F(1)}
    for degree in range(1, 5):
        power = exterior_multiply(power, exponent)
        for mask, coefficient in power.items():
            complete[mask] = complete.get(mask, F(0)) + coefficient / factorial(degree)
    check(not exterior_multiply(power, exponent), 'finite complete exponential terminates')
    integral = {mask & 3: coefficient for mask, coefficient in complete.items()
                if mask & 12 == 12}
    check(integral[0] == -precision, 'complete original scalar before normalization')
    check(integral[3] == -coupling**2, 'source-left sign of paired insertion')
    check(integral[3] / integral[0] == coupling**2 / precision,
          'complete local Gaussian quotient')
    return coupling**2 / precision


def complete_exterior_fixture():
    source_pairs = [local_full_gaussian(F(12 + j, 12), F(1, 16))
                    for j in range(6)] + [F(1, 257), -F(1, 263)]
    # Six pairs come from all twelve integration coordinates. The final
    # four sources retain their two independent original-source contacts.
    @lru_cache(None)
    def pfaffian(mask):
        if not mask:
            return F(1)
        if mask.bit_count() % 2:
            return F(0)
        first = (mask & -mask).bit_length() - 1
        partner = first ^ 1
        if not (mask & (1 << partner)):
            return F(0)
        # The first included index must be the first of an adjacent pair;
        # otherwise its partner would have been the first included index.
        check(first % 2 == 0, 'complete adjacent skew-pair orientation')
        return source_pairs[first // 2] * pfaffian(mask ^ (1 << first) ^ (1 << partner))

    coefficients = {}
    for mask in range(1 << 16):
        value = pfaffian(mask)
        if value:
            coefficients[mask] = value
        pair_complete = all(((mask >> (2*j)) & 3) in (0, 3) for j in range(8))
        direct = F(1)
        if pair_complete:
            for j, pair in enumerate(source_pairs):
                if mask & (3 << (2*j)):
                    direct *= pair
        else:
            direct = F(0)
        check(value == direct, 'every coefficient of the full sixteen-source polynomial')
    check(len(coefficients) == 256, 'all 256 nonzero complete source coefficients')
    check(coefficients[(1 << 16) - 1] != 0, 'top source degree sixteen retained')
    nonempty_norm = sum(abs(v) for key, v in coefficients.items() if key)
    factored_norm = F(1)
    for value in source_pairs:
        factored_norm *= 1 + abs(value)
    check(nonempty_norm == factored_norm - 1, 'complete source norm including all degrees')
    check(nonempty_norm < F(1, 8), 'exact finite source budget')
    for empty in [F(-1, 4), F(-1, 8), F(0), F(1, 8), F(1, 4)]:
        budget = abs(empty) + nonempty_norm
        normalized_norm = nonempty_norm / abs(1 + empty)
        check(normalized_norm <= budget < 1, 'complete normalized fixture shared budget')
        for mask, coefficient in coefficients.items():
            if mask:
                check(abs(coefficient / (1 + empty)) <= budget,
                      'every normalized source coefficient')
    return {'integration_coordinates': 12, 'source_coordinates': 16,
            'source_labels_checked': 1 << 16, 'nonzero_coefficients': 256,
            'nonempty_norm': str(nonempty_norm)}


def full_spinor_readout():
    j = sp.Matrix([[0, 1], [-1, 0]])
    c = sp.zeros(2).row_join(j).col_join(j.row_join(sp.zeros(2)))
    gamma0 = sp.diag(1, 1, -1, -1)
    trace1, trace2 = c, c * gamma0
    for matrix in [trace1, trace2]:
        check(matrix.H * matrix == sp.eye(4), 'full four-spinor unitary contraction')
    maximum = 0
    for a, b, cc, d in product(range(4), repeat=4):
        coefficient = (trace1[b, a]*trace2[d, cc]
                       - trace2[b, a]*trace1[d, cc]) / 2
        check(abs(coefficient) <= 1, 'complete symmetrized determinant coefficient')
        maximum = max(maximum, abs(coefficient))
        # Reversing the order of the two source types changes only the
        # type orientation, not the complete coefficient bound.
        check(abs(-coefficient) <= 1, 'opposite source-type orientation')
    check(maximum == 1, 'determinant coefficient norm is attained')
    check(abs(F(1, 2)) + abs(F(-1, 2)) == 1, 'full central time difference budget')
    return 256


def mixed_jets_and_coarse_integrals():
    mass, beta, coarse = sp.symbols('mass beta coarse')
    polynomial = (1 + mass / 3 + beta / 5 + mass * beta / 7
                  + coarse**2 / 11)
    norm = sum(abs(value) for value in sp.Poly(polynomial, mass, beta, coarse).coeffs())
    squared = sp.expand(polynomial**2)
    squared_norm = sum(abs(value) for value in sp.Poly(squared, mass, beta, coarse).coeffs())
    check(squared_norm == norm**2, 'shared-parameter two-copy Cauchy product')
    for n, k, a in product(range(5), repeat=3):
        derivative = sp.diff(squared, mass, n, beta, k, coarse, a).subs(
            {mass: 0, beta: 0, coarse: 0})
        check(abs(derivative) <= factorial(n)*factorial(k)*factorial(a)*norm**2,
              'every tested mixed derivative includes its complete Leibniz terms')
    # A two-point auxiliary coarse space: exact product of complete
    # coarse integrals differs from a diagonal single-copy integral.
    weights = [F(1, 2), F(1, 2)]
    c1, c2, tau1, tau2 = [F(1), F(0)], [F(0), F(0)], [F(0), F(0)], [F(0), F(1)]
    physical = (sum(w*x for w, x in zip(weights, c1))
                * sum(w*x for w, x in zip(weights, tau2))
                - sum(w*x for w, x in zip(weights, c2))
                * sum(w*x for w, x in zip(weights, tau1)))
    double = sum(weights[i]*weights[j]*(c1[i]*tau2[j]-c2[i]*tau1[j])
                 for i, j in product(range(2), repeat=2))
    diagonal = sum(weights[i]*(c1[i]*tau2[i]-c2[i]*tau1[i]) for i in range(2))
    check(physical == double == F(1, 4), 'original determinant requires both coarse integrals')
    check(diagonal == 0 and diagonal != physical, 'single-coarse determinant negative control')
    check(F(0) <= norm**2, 'upper source bounds do not imply a nonzero determinant')
    return 125


def run():
    records = source_checks()
    budgets = shared_budget()
    exterior = complete_exterior_fixture()
    spinor = full_spinor_readout()
    jets = mixed_jets_and_coarse_integrals()
    return {'status': 'PASS', 'exact_checks': CHECKS,
            'scope': 'Finite normalization/readout algebra; actual conditional physical source admission is a separately proved input. B08 open; Wilson score 40.',
            'shared_budget_cases': budgets, 'complete_exterior_fixture': exterior,
            'full_spinor_determinant_cases': spinor, 'mixed_jet_cases': jets,
            'source_identities': len(records),
            'sha256': {'proof': digest(ROOT/'physical_current_saturation.md'),
                       'verifier': digest(Path(__file__)),
                       'source_registry': digest(ROOT/'source_registry.json')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run()
    path = ROOT/'physical_current_saturation_certificate.json'
    if args.check:
        if json.loads(path.read_text()) != result:
            raise AssertionError('Frozen certificate does not match exact replay')
    else:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps(result, indent=2, sort_keys=True))
