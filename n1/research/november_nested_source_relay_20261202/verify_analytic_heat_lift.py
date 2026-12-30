#!/usr/bin/env python3
"""Exact source-compensator and constant checks for the analytic heat lift."""
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('cell_replay', HERE / 'verify_cell_low_modes.py')
cell = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cell)


class Gaussian:
    """A Gaussian rational, without binary floating-point complex arithmetic."""
    def __init__(self, real=0, imag=0):
        self.real, self.imag = F(real), F(imag)

    @staticmethod
    def cast(other):
        return other if isinstance(other, Gaussian) else Gaussian(other)

    def __add__(self, other):
        other = self.cast(other)
        return Gaussian(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __eq__(self, other):
        other = self.cast(other)
        return self.real == other.real and self.imag == other.imag

    def __bool__(self):
        return bool(self.real or self.imag)

    def absolute_square(self):
        return self.real ** 2 + self.imag ** 2

    def l1(self):
        return abs(self.real) + abs(self.imag)


def source_compensator_checks():
    checks = Counter()
    C = cell.charge(8)
    # A real color rotation repeated on all four spin components.
    O = cell.zeros(8)
    for spin in range(4):
        O[spin][spin] = O[spin + 4][spin + 4] = F(3, 5)
        O[spin][spin + 4] = F(-4, 5)
        O[spin + 4][spin] = F(4, 5)
    assert cell.multiply(cell.transpose(O), O) == cell.identity(8)
    assert cell.multiply(cell.multiply(cell.transpose(O), C), O) == C
    checks['original_charge_and_full_spin_rotation'] += 2
    # Positive, invertible, charge-symmetric reference; covariance norm is1.
    reference_diagonal = cell.zeros(8)
    for pair, value in enumerate((1, 2, 2, 3)):
        reference_diagonal[2 * pair][2 * pair + 1] = F(value)
        reference_diagonal[2 * pair + 1][2 * pair] = F(-value)
    reference = cell.multiply(cell.multiply(O, reference_diagonal), cell.transpose(O))
    reference_pf = cell.pfaffian(reference)
    assert reference_pf == 12
    checks['reference_orientation'] += 1
    pair_rows = cell.transpose(O)
    source_sets = [(), (0, 1), (2, 3), (0, 1, 4, 5), (0, 1, 2, 3, 4, 5), tuple(range(8))]
    singular_nonzero = 0
    negative_vacua = 0
    complex_nonzero = 0
    for weights in ((Gaussian(0), Gaussian(0)),
                    (Gaussian(1), Gaussian(F(1, 3))),
                    (Gaussian(F(3, 2)), Gaussian(F(1, 3))),
                    (Gaussian(F(1, 2), F(1, 3)), Gaussian(F(1, 4), F(-1, 5)))):
        paired_weights = (weights[0], weights[0], weights[1], weights[1])
        compensator_diagonal = cell.zeros(8)
        for pair, weight in enumerate(paired_weights):
            compensator_diagonal[2 * pair][2 * pair + 1] = weight
            compensator_diagonal[2 * pair + 1][2 * pair] = -weight
        compensator = cell.multiply(cell.multiply(O, compensator_diagonal), cell.transpose(O))
        physical = cell.add(reference, cell.scale(compensator, F(-1)))
        vacuum = Gaussian.cast(cell.pfaffian(physical))
        if not vacuum.imag and vacuum.real < 0:
            negative_vacua += 1
        for selected in source_sets:
            rows = [cell.identity(8)[i] for i in selected]
            exact = Gaussian.cast(cell.pfaffian(cell.bordered(physical, rows)))
            total = Gaussian()
            omitted_vacuum_term = Gaussian.cast(cell.pfaffian(cell.bordered(reference, rows)))
            for size in range(5):
                for subset in itertools.combinations(range(4), size):
                    if len(rows) + 2 * size > 8:
                        # This coefficient is exactly zero by exterior degree.
                        checks['retained_zero_by_full_exterior_degree'] += 1
                        continue
                    added_rows = [pair_rows[coordinate] for pair in subset for coordinate in (2 * pair, 2 * pair + 1)]
                    coefficient = Gaussian(1)
                    for pair in subset:
                        coefficient *= paired_weights[pair]
                    full_reference_cofactor = cell.pfaffian(cell.bordered(reference, rows + added_rows))
                    total += coefficient * full_reference_cofactor
                    checks['complete_compensator_terms'] += 1
            assert exact == total
            price = F(reference_pf)
            for weight in paired_weights:
                price *= 1 + weight.l1()
            assert exact.absolute_square() <= price * price
            checks['complete_compensator_identities'] += 1
            checks['rational_absolute_envelope_controls'] += 1
            if not vacuum and exact:
                singular_nonzero += 1
            if exact.imag:
                complex_nonzero += 1
            if exact != omitted_vacuum_term:
                checks['discarded_compensator_negative_controls'] += 1
        repeated_rows = [cell.identity(8)[0], cell.identity(8)[0]]
        assert not cell.pfaffian(cell.bordered(physical, repeated_rows))
        checks['dependent_original_row_controls'] += 1
    assert singular_nonzero > 0 and negative_vacua > 0 and complex_nonzero > 0
    checks['nontrivial_scope_guards'] += 3
    return checks, {
        'nonzero_saturated_readings': singular_nonzero,
        'negative_original_vacua': negative_vacua,
        'nonzero_complex_readings': complex_nonzero,
    }


def run(source_root):
    checks = Counter()
    for b in (3, 9, 27, 81, 243):
        bb = b * b
        assert F(3, 64 * bb) - F(1, 32 * bb) == F(1, 64 * bb)
        assert F(1, 16 * bb) * (16 * bb) == 1
        assert F(3, 4 * bb) * F(50, 49) ** 4 < F(7, 8 * bb)
        rho = F(1, 65536 * bb)
        assert 16 * bb * 32 * rho == F(1, 128)
        assert 64 * bb * 160 * rho == F(5, 32)
        assert 64 * bb / (1 - F(5, 32)) == F(2048, 27) * bb < 128 * bb
        assert 2 * rho <= F(1, 2) and 16 * (b - 1) * rho <= F(1, 2)
        checks['gap_chart_trace_rational_constants'] += 7
    assert F(128, 127) < 2
    assert 24 * F(50, 49) ** 4 < 28
    assert 48 * F(7, 6) * F(128, 127) == F(7168, 127) < 64
    assert 48 * F(50, 49) ** 4 * F(128, 127) < 64
    checks['coarse_volume_compensator_constants'] += 4
    part, nontrivial = source_compensator_checks()
    checks.update(part)
    enumerated_terms = checks.pop('complete_compensator_terms')
    degree_zero_terms = checks.pop('retained_zero_by_full_exterior_degree')
    if source_root is not None:
        manifest = json.loads((HERE / 'cell_low_modes_sources.json').read_text())
        for record in manifest['sources']:
            raw = (source_root / record['path']).read_bytes()
            value = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
            assert value == record['git_blob_sha'], (record['path'], value)
            checks['immutable_source_blobs'] += 1
    return {
        'status': 'passed',
        'arithmetic': 'rational and Gaussian-rational, with no binary floating point',
        'checks_by_suite': dict(sorted(checks.items())),
        'counted_exact_assertions': sum(checks.values()),
        'enumerated_compensator_terms': enumerated_terms,
        'terms_zero_by_full_exterior_degree': degree_zero_terms,
        'nontrivial_fixture_counts': nontrivial,
        'scope': 'Exact finite full-pair compensator and numerical-margin replay, including singular physical saturation and complex source coefficients; no Haar integral, all-scale induction or Lean proof.',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-root', type=Path)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    result = run(args.source_root)
    print(json.dumps(result, indent=2, sort_keys=True) if args.json else result)
