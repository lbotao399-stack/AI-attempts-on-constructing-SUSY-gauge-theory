#!/usr/bin/env python3
"""Exact complete affine-mass control; this is not a Wilson lattice.

All twelve Grassmann generators and every external source subset remain.
Polynomial coefficients are Fractions. Two independent constructions are
compared: multiplication of the complete finite Grassmann exponential and
recursive complementary Pfaffians. No floating-point comparisons occur.
"""
from __future__ import annotations

from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json

ZERO = (Q(0),)
ONE = (Q(1),)
FULL = (1 << 12) - 1


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p) or ZERO


def add(a, b):
    p = [Q(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        p[i] += v
    for i, v in enumerate(b):
        p[i] += v
    return trim(p)


def scale(a, q):
    return trim(q * v for v in a)


def mul(a, b):
    p = [Q(0)] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            p[i + j] += v * w
    return trim(p)


def diff(a):
    return trim(i * a[i] for i in range(1, len(a)))


def value(a, m):
    ans = Q(0)
    for v in reversed(a):
        ans = ans * m + v
    return ans


def wedge_sign(a, b):
    assert not a & b
    parity = 0
    while a:
        low = a & -a
        parity ^= (b & (low - 1)).bit_count() & 1
        a -= low
    return -1 if parity else 1


def wedge(p, q):
    result = {}
    for a, ca in p.items():
        for b, cb in q.items():
            if a & b:
                continue
            term = scale(mul(ca, cb), wedge_sign(a, b))
            result[a | b] = add(result.get(a | b, ZERO), term)
    return {a: c for a, c in result.items() if c != ZERO}


def polynomial_pfaffians(matrix):
    @lru_cache(None)
    def pf(mask):
        if mask == 0:
            return ONE
        if mask.bit_count() & 1:
            return ZERO
        i = (mask & -mask).bit_length() - 1
        remaining = mask ^ (1 << i)
        answer = ZERO
        pos = 0
        for j in range(i + 1, 12):
            if remaining & (1 << j):
                term = mul(matrix[i][j], pf(remaining ^ (1 << j)))
                answer = add(answer, scale(term, (-1) ** pos))
                pos += 1
        return answer
    return pf


def rational_pfaffians(matrix):
    @lru_cache(None)
    def pf(mask):
        if mask == 0:
            return Q(1)
        if mask.bit_count() & 1:
            return Q(0)
        i = (mask & -mask).bit_length() - 1
        remaining = mask ^ (1 << i)
        answer = Q(0)
        pos = 0
        for j in range(i + 1, 12):
            if remaining & (1 << j):
                answer += ((-1) ** pos) * matrix[i][j] * pf(
                    remaining ^ (1 << j))
                pos += 1
        return answer
    return pf


def inverse_source_matrix(m, h):
    x = 2 + m
    denominator = x * x - h * h
    b = [[Q(0) for _ in range(6)] for _ in range(6)]
    db = [[Q(0) for _ in range(6)] for _ in range(6)]
    for color in range(3):
        i, j = color, color + 3
        b[i][i] = b[j][j] = x / denominator
        b[i][j] = b[j][i] = -h / denominator
        db[i][i] = db[j][j] = -(x*x + h*h) / denominator**2
        db[i][j] = db[j][i] = 2*h*x / denominator**2
    matrix = [[Q(0) for _ in range(12)] for _ in range(12)]
    derivative = [[Q(0) for _ in range(12)] for _ in range(12)]
    for i in range(6):
        for j in range(6):
            matrix[i][j+6] = b[i][j]
            matrix[j+6][i] = -b[i][j]
            derivative[i][j+6] = db[i][j]
            derivative[j+6][i] = -db[i][j]
    return matrix, derivative


def ratio_and_derivative(numerator, denominator, m):
    n, d = value(numerator, m), value(denominator, m)
    return n/d, (value(diff(numerator), m)*d - n*value(diff(denominator), m))/d**2


def run():
    even = [mask for mask in range(1 << 12) if mask.bit_count() % 2 == 0]
    assert len(even) == 2048
    counters = dict(polynomial_source_identities=0, odd_source_identities=0,
                    full_mass_mark_identities=0,
                    normalized_source_identities=0, normalized_mass_identities=0,
                    complete_minor_bounds=0, ward_identities=0,
                    determinant_zero_controls=0, kernel_saturated_controls=0)
    cases = []
    ward_records = []
    for epsilon in (Q(1, 16), Q(1, 257)):
        for v in (Q(0), -epsilon, -2*epsilon):
            h = epsilon + v
            matrix = [[ZERO for _ in range(12)] for _ in range(12)]
            for color in range(3):
                for spin in range(2):
                    i = color + 3*spin
                    matrix[i][i+6] = (Q(2), Q(1))
                    matrix[i+6][i] = (Q(-2), Q(-1))
                    j = color + 3*(1-spin)
                    matrix[i][j+6] = (h,)
                    matrix[j+6][i] = (-h,)
            gaussian = {0: ONE}
            for i in range(12):
                for j in range(i+1, 12):
                    if matrix[i][j] != ZERO:
                        gaussian = wedge(gaussian, {
                            0: ONE,
                            (1 << i) | (1 << j): scale(matrix[i][j], -1)})
            mass_insertion = {(1 << i) | (1 << (i+6)): ONE for i in range(6)}
            marked_gaussian = wedge(mass_insertion, gaussian)
            pf = polynomial_pfaffians(matrix)
            # For six canonical pairs Pf(C)=(-1)^15=-1.
            normalization = scale(pf(FULL), -1)
            expected_z = mul(mul((4-h*h, Q(4), Q(1)),
                                (4-h*h, Q(4), Q(1))),
                             (4-h*h, Q(4), Q(1)))
            assert normalization == expected_z
            numerators = {}
            for mask in even:
                complement = FULL ^ mask
                sign = wedge_sign(mask, complement)
                # All left-placed external-source signs and orientation retained.
                direct = scale(gaussian.get(complement, ZERO),
                               -sign * ((-1) ** (mask.bit_count()//2)))
                cofactor = scale(pf(complement), -sign)
                assert direct == cofactor
                counters['polynomial_source_identities'] += 1
                direct_mark = scale(marked_gaussian.get(complement, ZERO),
                                    sign * ((-1) ** (mask.bit_count()//2)))
                assert diff(direct) == direct_mark
                counters['full_mass_mark_identities'] += 1
                numerators[mask] = direct
                assert len(direct)-1 <= 6-mask.bit_count()//2 or direct == ZERO
            for mask in range(1 << 12):
                if mask.bit_count() & 1:
                    assert gaussian.get(FULL ^ mask, ZERO) == ZERO
                    assert marked_gaussian.get(FULL ^ mask, ZERO) == ZERO
                    assert pf(FULL ^ mask) == ZERO
                    counters['odd_source_identities'] += 1
            for m in (Q(-1, 4), Q(0), Q(1, 4)):
                x = 2 + m
                assert x - abs(h) >= Q(13, 8)
                assert x + abs(h) <= Q(19, 8)
                z = value(normalization, m)
                assert z >= Q(13, 8)**6
                inverse, derivative = inverse_source_matrix(m, h)
                source_pf = rational_pfaffians(inverse)
                full_source = {mask: (source_pf(mask),) for mask in even
                               if source_pf(mask)}
                derivative_quadratic = {
                    (1 << i) | (1 << j): (derivative[i][j],)
                    for i in range(12) for j in range(i+1, 12)
                    if derivative[i][j]}
                differentiated_source = wedge(full_source, derivative_quadratic)
                for mask in even:
                    n, dn = ratio_and_derivative(numerators[mask], normalization, m)
                    assert n == source_pf(mask)
                    counters['normalized_source_identities'] += 1
                    assert dn == differentiated_source.get(mask, ZERO)[0]
                    counters['normalized_mass_identities'] += 1
                    k = mask.bit_count()//2
                    assert abs(value(numerators[mask], m)) <= (x+abs(h))**(6-k)
                    assert abs(n) <= Q(8, 13)**k
                    counters['complete_minor_bounds'] += 2
                c1 = 3*source_pf((1 << 0) | (1 << 9))
                tau2 = 3*source_pf((1 << 0) | (1 << 6))
                diag2 = 3*source_pf((1 << 3) | (1 << 9))
                s1, b1 = 2*c1 + epsilon*diag2, v*diag2
                assert s1 + b1 + m*c1 == 0
                counters['ward_identities'] += 1
                if h == 0:
                    assert c1*tau2 == 0
                    assert s1 != 0
                    counters['determinant_zero_controls'] += 1
                    ward_records.append(dict(epsilon=str(epsilon), v=str(v),
                                             m=str(m), determinant='0',
                                             normalizer=str(z)))
                else:
                    mass = -s1/c1
                    assert mass == m-v*(m+2)/h
                    denominator = (4-h*h, Q(4), Q(1))
                    c, dc = ratio_and_derivative((-3*h,), denominator, m)
                    s, ds = ratio_and_derivative((-6*v, 3*epsilon), denominator, m)
                    b, db = ratio_and_derivative((6*v, 3*v), denominator, m)
                    slope = (-ds*c+s*dc)/c**2
                    mu = b/c
                    # Single residual insertion: all scalar normalization pieces cancel.
                    residual_slope = 1 + (db - mu*dc)/c
                    assert slope == residual_slope == epsilon/h
                    if v == 0:
                        assert mass == m and slope == 1
                    if v == -2*epsilon:
                        assert mass == -m-4 and slope == -1
                        assert abs(mass) >= Q(15, 4)
                    counters['ward_identities'] += 3
                    ward_records.append(dict(epsilon=str(epsilon), v=str(v),
                                             m=str(m), ward_mass=str(mass),
                                             derivative=str(slope), normalizer=str(z)))
            if h:
                # A physical inverse is absent here; the polynomial marks still agree.
                kernel_mass = -2 + abs(h)
                assert value(normalization, kernel_mass) == 0
                saturated = sum((1 << i) | (1 << (i+6)) for i in range(3))
                assert saturated.bit_count() == 6
                assert value(numerators[saturated], kernel_mass) != 0
                counters['kernel_saturated_controls'] += 1
            cases.append(dict(epsilon=str(epsilon), v=str(v),
                              normalizer_coefficients=[str(x) for x in normalization]))
    certificate = {
        'claim': 'Exact auxiliary affine-mass control, not a Wilson lattice certificate',
        'arithmetic': 'fractions.Fraction; no floating point',
        'majorana_generators': 12,
        'colors': 3,
        'external_source_subsets_per_case': 4096,
        'even_external_source_subsets_per_case': 2048,
        'odd_external_source_subsets': 'All identically zero; none discarded',
        'full_affine_polynomial_families': len(cases),
        'rational_positive_domain_cases': len(ward_records),
        'gap_lower_bound': '13/8',
        'inverse_upper_bound': '8/13',
        'normalizer_lower_bound': '(13/8)^6',
        'counters': counters,
        'polynomial_families': cases,
        'ward_cases': ward_records,
        'physical_scope': 'Finite algebraic identities and conditioning obstruction only',
        'status': 'passed',
    }
    target = Path(__file__).with_name('ward_residual_certificate.json')
    target.write_text(json.dumps(certificate, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'certificate': str(target),
                      'counters': counters}, indent=2))


if __name__ == '__main__':
    run()
