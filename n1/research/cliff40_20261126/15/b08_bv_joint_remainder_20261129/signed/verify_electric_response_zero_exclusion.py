#!/usr/bin/env python3
"""Exact auxiliary algebra; no original gauge integral is evaluated.

Author: ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance.
Human operator: Li Botao. Standard-library arithmetic only.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


class Polynomial:
    def __init__(self, terms=None):
        self.terms = {k: Fraction(v) for k, v in (terms or {}).items() if v}

    @staticmethod
    def coerce(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial({(): Fraction(value)})

    def __add__(self, other):
        result = dict(self.terms)
        for monomial, coefficient in self.coerce(other).terms.items():
            result[monomial] = result.get(monomial, Fraction(0)) + coefficient
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        result = {}
        for first, a in self.terms.items():
            for second, b in self.coerce(other).terms.items():
                key = tuple(sorted(first + second))
                result[key] = result.get(key, Fraction(0)) + a * b
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, degree):
        assert isinstance(degree, int) and degree >= 0
        result = self.coerce(1)
        for _ in range(degree):
            result = result * self
        return result


def symbols(*names):
    return tuple(Polynomial({(name,): 1}) for name in names)


def zero(polynomial):
    assert not polynomial.terms, polynomial.terms


def group_complete_identities():
    c1, c2, derivative1, derivative2, tau1, tau2 = symbols(
        'c1', 'c2', 'derivative1', 'derivative2', 'tau1', 'tau2')
    wronskian = c1 * derivative1 - c2 * derivative2
    numerator = derivative1 * tau1 - derivative2 * tau2
    determinant = c1 * tau2 - c2 * tau1
    zero(wronskian * tau1 - c1 * numerator - derivative2 * determinant)
    zero(wronskian * tau2 - c2 * numerator - derivative1 * determinant)
    zero(wronskian**2 * (tau1**2 + tau2**2)
         - numerator**2 * (c1**2 + c2**2)
         - determinant**2 * (derivative1**2 + derivative2**2)
         - 2 * numerator * determinant * (c1 * derivative2 + c2 * derivative1))
    s1 = derivative2 - 2 * tau1
    s2 = derivative1 - 2 * tau2
    zero(s2 * tau1 - s1 * tau2 - numerator)

    b1, b2, mass, residual1, residual2 = symbols(
        'b1', 'b2', 'mass', 'force_residual1', 'force_residual2')
    finite_s1 = -b1 - mass * c1 + residual1
    finite_s2 = -b2 - mass * c2 + residual2
    zero(finite_s2 * tau1 - finite_s1 * tau2 - mass * determinant
         - b1 * tau2 + b2 * tau1 - residual2 * tau1 + residual1 * tau2)
    # Both force contacts survive unless separately evaluated as zero.
    omitted = (finite_s2 * tau1 - finite_s1 * tau2 - mass * determinant
               - b1 * tau2 + b2 * tau1)
    assert omitted.terms
    return {
        'name': 'complete current inverse, scalar square and finite Ward residual',
        'polynomial_identities': 5,
        'omitted_force_contact_detected': True,
        'physical_Wronskian_strictness': 'imported; not proved by this replay',
    }


def positive_semidefinite(first, mixed, second):
    return first >= 0 and second >= 0 and first * second - mixed * mixed >= 0


def fraction_text(value):
    return str(Fraction(value))


def group_origin_test():
    first, mixed, second, center1, center2 = symbols(
        'error11', 'error12', 'error22', 'center1', 'center2')
    zero((first - center1**2) * (second - center2**2)
         - (mixed - center1 * center2)**2
         - first * second + mixed**2
         + second * center1**2 - 2 * mixed * center1 * center2
         + first * center2**2)

    # Exact auxiliary enclosures. They are not original physical centers.
    fixtures = [
        ('positive_mixed_compatible', (1, Fraction(3, 5), 1),
         (Fraction(4, 5), Fraction(4, 5)), False),
        ('negative_mixed_excludes', (1, Fraction(-3, 5), 1),
         (Fraction(4, 5), Fraction(4, 5)), True),
        ('rank_one_boundary', (1, 1, 1), (1, 1), False),
        ('rank_one_diagonal_exclusion', (1, 1, 1), (2, 2), True),
        ('rank_one_off_range_exclusion', (1, 1, 1), (1, -1), True),
        ('zero_error_zero_center', (0, 0, 0), (0, 0), False),
        ('zero_error_nonzero_center', (0, 0, 0), (0, 1), True),
    ]
    results = []
    for name, entries, centers, expected in fixtures:
        a, b, c = map(Fraction, entries)
        x, y = map(Fraction, centers)
        assert positive_semidefinite(a, b, c)
        aa, bb, cc = a - x*x, b - x*y, c - y*y
        excluded = not positive_semidefinite(aa, bb, cc)
        criterion = (x*x > a or y*y > c
                     or a*c - b*b < c*x*x - 2*b*x*y + a*y*y)
        assert excluded == criterion == expected, name
        results.append({
            'name': name,
            'error_entries_11_12_22': list(map(fraction_text, (a, b, c))),
            'finite_centers': list(map(fraction_text, (x, y))),
            'matrix_difference_entries_11_12_22': list(map(fraction_text, (aa, bb, cc))),
            'matrix_difference_determinant': fraction_text(aa*cc - bb*bb),
            'simultaneous_zero_excluded': excluded,
        })
    return {
        'name': 'complete signed origin criterion, including all singular cases',
        'determinant_polynomial_identity': True,
        'fixtures': results,
        'fixture_scope': 'exact auxiliary scalar enclosures; no Wilson source evaluated',
    }


def verify_inputs(directory):
    provenance = json.loads((directory / 'source_provenance.json').read_text())
    assert provenance['input_commit'] == '24f76c47a2763848e40f95aaaa58f7ffc485c0eb'
    assert provenance['input_tree'] == '2f75db6d0d602b982712ed7fb82e1319ecd95dd0'
    checked = []
    for row in provenance['inputs']:
        data = (directory / row['local_path']).read_bytes()
        assert len(data) == row['bytes'], row['local_path']
        assert hashlib.sha256(data).hexdigest() == row['sha256'], row['local_path']
        assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == row['git_blob'], row['local_path']
        checked.append(row['local_path'])
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    inputs = verify_inputs(directory)
    groups = [group_complete_identities(), group_origin_test()]
    result = {
        'status': 'passed',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao',
        'input_commit': '24f76c47a2763848e40f95aaaa58f7ffc485c0eb',
        'scientific_method_groups_passed': len(groups),
        'method_scope': 'exact algebraic certification reduction only',
        'provenance_files_verified_separately': inputs,
        'groups': groups,
        'physical_signed_centers_evaluated': 0,
        'physical_weighted_families_evaluated': 0,
        'nine_family_count_is_not_operation_count': True,
        'score_credit': 0,
        'author_replay_is_not_independent_review': True,
        'bound_files': [
            {'path': name, 'sha256': hashlib.sha256((directory / name).read_bytes()).hexdigest()}
            for name in ('electric_response_zero_exclusion.md',
                         'verify_electric_response_zero_exclusion.py',
                         'source_provenance.json')
        ],
    }
    output = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.write_receipt:
        (directory / 'electric_response_zero_exclusion_certificate.json').write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
