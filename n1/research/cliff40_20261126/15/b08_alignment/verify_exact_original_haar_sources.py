#!/usr/bin/env python3
"""Exact complete local original-Haar source calculation, no sampling.

Author: ChatGPT, GPT-6 Astra Pro, b08_new_scope agent; Li Botao operator.
Use --write to create the certificate, --check to require exact replay.
The generator order is eta[a,color], then psi[a,color], a=0,1,2,3.
"""

import argparse
import hashlib
import json
from pathlib import Path
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, lcm


def qpoly_mul(left, right):
    out = defaultdict(int)
    for p, a in left.items():
        for q, b in right.items():
            out[tuple(x + y for x, y in zip(p, q))] += a * b
    return {p: a for p, a in out.items() if a}


def qpoly_add(left, right):
    out = defaultdict(int, left)
    for p, a in right.items():
        out[p] += a
    return {p: a for p, a in out.items() if a}


def qpoly_scale(poly, value):
    return {p: value * a for p, a in poly.items() if value * a}


def eps(t):
    if len(set(t)) != 3:
        return 0
    return (-1) ** sum(t[i] > t[j] for i in range(3) for j in range(i + 1, 3))


def rotation(i, j):
    out = defaultdict(int)
    if i == j:
        for k in range(4):
            p = [0] * 4
            p[k] = 2
            out[tuple(p)] += 1 if k == 0 else -1
    p = [0] * 4
    p[i + 1] += 1
    p[j + 1] += 1
    out[tuple(p)] += 2
    for k in range(3):
        if eps((i, j, k)):
            p = [0] * 4
            p[0] = p[k + 1] = 1
            out[tuple(p)] += 2 * eps((i, j, k))
    return {p: a for p, a in out.items() if a}


@lru_cache(None)
def sphere_monomial(p):
    if any(x % 2 for x in p):
        return Fraction(0)
    r = tuple(x // 2 for x in p)
    numerator = 1
    denominator = 4 ** sum(r) * factorial(sum(r) + 1)
    for x in r:
        numerator *= factorial(2 * x)
        denominator *= factorial(x)
    return Fraction(numerator, denominator)


@lru_cache(None)
def direct_moment(entries):
    out = {(0, 0, 0, 0): 1}
    for i, j in entries:
        out = qpoly_mul(out, rotation(i, j))
    return sum((a * sphere_monomial(p) for p, a in out.items()), Fraction(0))


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def tensor_moment(entries):
    n = len(entries)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return Fraction(0)
    left, right = zip(*entries)
    if n == 2:
        return Fraction(int(left[0] == left[1] and right[0] == right[1]), 3)
    if n == 3:
        return Fraction(eps(left) * eps(right), 6)
    assert n == 4
    rows = [int(all(left[i] == left[j] for i, j in pairing)) for pairing in PAIRINGS]
    cols = [int(all(right[i] == right[j] for i, j in pairing)) for pairing in PAIRINGS]
    return Fraction(5 * sum(x * y for x, y in zip(rows, cols)) - sum(rows) * sum(cols), 30)


def block_states(a):
    out = [(0, 1, (), 0)]
    for i, j in product(range(3), repeat=2):
        mask = (1 << (3 * a + i)) | (1 << (12 + 3 * a + j))
        out.append((mask, 1, ((i, j),), 1))
    for rows in combinations(range(3), 2):
        for cols in combinations(range(3), 2):
            i = next(k for k in range(3) if k not in rows)
            j = next(k for k in range(3) if k not in cols)
            mask = sum(1 << (3 * a + k) for k in rows)
            mask += sum(1 << (12 + 3 * a + k) for k in cols)
            out.append((mask, -((-1) ** (i + j)), ((i, j),), 2))
    mask = sum(1 << (3 * a + k) for k in range(3))
    mask += sum(1 << (12 + 3 * a + k) for k in range(3))
    out.append((mask, -1, (), 3))
    return out


def full_polynomial():
    out = {}
    for states in product(*(block_states(a) for a in range(4))):
        mask = sum(s[0] for s in states)
        sign = (-1) ** sum(states[a][3] * states[b][3] for a in range(4) for b in range(a + 1, 4))
        entries = []
        for state in states:
            sign *= state[1]
            entries.extend(state[2])
        value = sign * tensor_moment(tuple(entries))
        if value:
            assert mask not in out
            out[mask] = value
    return out


def exterior_sign(left, right):
    parity = 0
    while left:
        last = left & -left
        parity ^= ((last - 1) & right).bit_count() & 1
        left -= last
    return 1 if not parity else -1


def exterior_mul(left, right):
    out = defaultdict(int)
    for p, a in left.items():
        for q, b in right.items():
            if not p & q:
                out[p | q] += exterior_sign(p, q) * a * b
    return {p: a for p, a in out.items() if a}


def exterior_qpoly_mul(left, right):
    out = {}
    for p, a in left.items():
        for q, b in right.items():
            if not p & q:
                contribution = qpoly_scale(qpoly_mul(a, b), exterior_sign(p, q))
                out[p | q] = qpoly_add(out.get(p | q, {}), contribution)
    return {p: a for p, a in out.items() if a}


def exact_single_spinor_check():
    norm_squared = {tuple(2 if i == j else 0 for i in range(4)): 1 for j in range(4)}
    one = {(0, 0, 0, 0): 1}
    norm_fourth = qpoly_mul(norm_squared, norm_squared)
    norm_sixth = qpoly_mul(norm_fourth, norm_squared)
    orthogonality_checks = 0
    for i, j in product(range(3), repeat=2):
        actual = {}
        for k in range(3):
            actual = qpoly_add(actual, qpoly_mul(rotation(k, i), rotation(k, j)))
        assert actual == (norm_fourth if i == j else {})
        orthogonality_checks += 1
    cofactor_checks = 0
    for i, j in product(range(3), repeat=2):
        rows = [k for k in range(3) if k != i]
        cols = [k for k in range(3) if k != j]
        actual = qpoly_add(qpoly_mul(rotation(rows[0], cols[0]), rotation(rows[1], cols[1])),
                           qpoly_scale(qpoly_mul(rotation(rows[0], cols[1]), rotation(rows[1], cols[0])), -1))
        actual = qpoly_scale(actual, (-1) ** (i + j))
        assert actual == qpoly_mul(norm_squared, rotation(i, j))
        cofactor_checks += 1
    determinant = {}
    for perm in product(range(3), repeat=3):
        if eps(perm):
            term = one
            for i, j in enumerate(perm):
                term = qpoly_mul(term, rotation(i, j))
            determinant = qpoly_add(determinant, qpoly_scale(term, eps(perm)))
    assert determinant == norm_sixth
    bilinear = {(1 << i) | (1 << (12 + j)): rotation(i, j)
                for i, j in product(range(3), repeat=2)}
    exponential = {0: one}
    power = {0: one}
    for n in range(1, 4):
        power = exterior_qpoly_mul(power, bilinear)
        for mask, poly in power.items():
            exponential[mask] = qpoly_add(exponential.get(mask, {}),
                                          qpoly_scale(poly, Fraction(1, factorial(n))))
    assert len(exponential) == 20
    for mask, sign, entries, degree in block_states(0):
        if degree == 0:
            expected = one
        elif degree == 1:
            expected = rotation(*entries[0])
        elif degree == 2:
            expected = qpoly_scale(qpoly_mul(norm_squared, rotation(*entries[0])), sign)
        else:
            expected = qpoly_scale(norm_sixth, -1)
        assert exponential[mask] == expected, (mask, degree)
    assert exterior_qpoly_mul(power, bilinear) == {}
    return {"full_single_spinor_terms": 20, "orthogonality_identities": orthogonality_checks,
            "cofactor_identities": cofactor_checks, "determinant_identity": True,
            "fourth_bilinear_power_zero": True}


def polynomial_digest(poly):
    data = ''.join(f'{mask:06x}:{value.numerator}/{value.denominator}\n'
                   for mask, value in sorted(poly.items())).encode()
    return hashlib.sha256(data).hexdigest()


def degree_data(poly):
    counts = defaultdict(int)
    norms = defaultdict(Fraction)
    for mask, value in poly.items():
        source_degree = (mask & 4095).bit_count()
        assert source_degree == (mask >> 12).bit_count()
        counts[source_degree] += 1
        norms[source_degree] += abs(value)
    return dict(sorted(counts.items())), dict(sorted(norms.items()))


def derivative(poly, index):
    bit = 1 << index
    out = {}
    for mask, value in poly.items():
        if mask & bit:
            sign = (-1) ** ((mask & (bit - 1)).bit_count())
            out[mask ^ bit] = sign * value
    return out


def color_rotation(poly, offset, i, j):
    out = defaultdict(Fraction)
    for a in range(4):
        for before, after, sign in ((i, j, 1), (j, i, -1)):
            bit = 1 << (offset + 3 * a + after)
            for mask, value in derivative(poly, offset + 3 * a + before).items():
                if not mask & bit:
                    out[mask | bit] += sign * exterior_sign(bit, mask) * value
    return {mask: value for mask, value in out.items() if value}


def check_sources(base):
    registry = json.loads((base / 'source_registry.json').read_text())
    checked = []
    for item in registry['sources']:
        content = (base / item['local']).read_bytes()
        actual = hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest()
        assert actual == item['git_blob'], item['local']
        sha256 = hashlib.sha256(content).hexdigest()
        assert sha256 == item['sha256'], item['local']
        checked.append({'path': item['path'], 'ref': item['ref'],
                        'git_blob': actual, 'sha256': sha256})
    return checked


def certificate(base):
    sources = check_sources(base)
    single_spinor = exact_single_spinor_check()
    count = 0
    for n in range(5):
        for entries in combinations_with_replacement(tuple(product(range(3), repeat=2)), n):
            assert direct_moment(entries) == tensor_moment(entries), entries
            count += 1
    ordered_count = 0
    for n in range(5):
        for entries in product(tuple(product(range(3), repeat=2)), repeat=n):
            assert direct_moment(tuple(sorted(entries))) == tensor_moment(entries)
            ordered_count += 1
    full = full_polynomial()
    assert len(full) == 10240
    degree_counts, degree_norms = degree_data(full)
    assert degree_counts == {0: 1, 2: 54, 3: 256, 4: 927, 5: 2304, 6: 3156,
                             7: 2304, 8: 927, 9: 256, 10: 54, 12: 1}
    assert degree_norms == {0: 1, 2: 18, 3: 64, 4: Fraction(603, 5), 5: Fraction(1152, 5),
                            6: Fraction(1548, 5), 7: Fraction(1152, 5), 8: Fraction(603, 5),
                            9: 64, 10: 18, 12: 1}
    scaled = {mask: int(value * 30) for mask, value in full.items() if mask}
    power = {0: 1}
    logarithm = defaultdict(Fraction)
    inverse = defaultdict(Fraction, {0: Fraction(1)})
    powers = []
    for order in range(1, 7):
        power = exterior_mul(power, scaled)
        powers.append(len(power))
        for mask, value in power.items():
            logarithm[mask] += Fraction((-1)**(order+1) * value, order * 30**order)
            inverse[mask] += Fraction((-1)**order * value, 30**order)
    assert exterior_mul(power, scaled) == {}
    logarithm = {mask: value for mask, value in logarithm.items() if value}
    inverse = {mask: value for mask, value in inverse.items() if value}
    logcounts, lognorms = degree_data(logarithm)
    assert len(logarithm) == 10239
    assert lognorms == {2: 18, 3: 64, 4: Fraction(228, 5), 5: Fraction(768, 5),
                        6: Fraction(2038, 5), 7: 128, 8: Fraction(9511, 25),
                        9: 640, 10: Fraction(100, 3), 12: Fraction(20096, 135)}
    inverse_denominator = lcm(*(value.denominator for value in inverse.values()))
    inverse_integer = {mask: int(value * inverse_denominator) for mask, value in inverse.items()}
    assert exterior_mul({mask: int(value * 30) for mask, value in full.items()}, inverse_integer) == {0: 30 * inverse_denominator}
    log_denominator = lcm(*(value.denominator for value in logarithm.values()))
    log_integer = {mask: int(value * log_denominator) for mask, value in logarithm.items()}
    restored = defaultdict(Fraction, {0: Fraction(1)})
    power = {0: 1}
    for order in range(1, 7):
        power = exterior_mul(power, log_integer)
        for mask, value in power.items():
            restored[mask] += Fraction(value, factorial(order) * log_denominator**order)
    restored = {mask: value for mask, value in restored.items() if value}
    assert restored == full
    remainder_norm = sum(v * Fraction(1, 12)**n for n, v in degree_norms.items()) - 1
    logarithm_norm = sum(v * Fraction(1, 12)**n for n, v in lognorms.items())
    assert remainder_norm == Fraction(7529171725733, 44580502241280) < Fraction(1, 4)
    assert logarithm_norm == Fraction(15515585509783, 94036996915200) < Fraction(1, 6)
    first_derivatives = [derivative(logarithm, i) for i in range(24)]
    for i in range(24):
        assert derivative(first_derivatives[i], i) == {}
        derivative_norm = sum(abs(value) * Fraction(1, 24) ** ((mask & 4095).bit_count())
                              * 2 ** ((mask >> 12).bit_count())
                              for mask, value in first_derivatives[i].items())
        assert derivative_norm <= logarithm_norm * (24 if i < 12 else Fraction(1, 2))
    for i, j in combinations(range(24), 2):
        ij = derivative(first_derivatives[j], i)
        ji = derivative(first_derivatives[i], j)
        assert ij == {mask: -value for mask, value in ji.items()}
    for offset in (0, 12):
        for i, j in combinations(range(3), 2):
            assert color_rotation(full, offset, i, j) == {}
            assert color_rotation(logarithm, offset, i, j) == {}
    cubic_mask = sum(1 << i for i in range(3)) + sum(1 << (12 + i) for i in range(3))
    assert full[cubic_mask] == logarithm[cubic_mask] == -1
    reflected_average = {mask: value for mask, value in full.items()
                         if (mask & 4095).bit_count() % 2 == 0}
    assert reflected_average.get(cubic_mask, 0) == 0
    assert reflected_average != full
    quadratic_mask = (1 << 0) | (1 << 3) | (1 << 12) | (1 << 15)
    assert full[quadratic_mask] == logarithm[quadratic_mask] == Fraction(-1, 3)
    assert tensor_moment(((0, 0), (1, 1), (2, 2))) == Fraction(1, 6)
    return {
        'claim': 'complete local original-Haar source polynomial and logarithm; no B08 completion',
        'author': 'ChatGPT, GPT-6 Astra Pro, b08_new_scope research agent',
        'human_operator': 'Li Botao',
        'arithmetic': 'Python standard library exact integers and fractions; no floating point',
        'proof_sha256': hashlib.sha256((base / 'exact_original_haar_sources.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_inputs': sources,
        'single_spinor': single_spinor,
        'haar_moments': {'unordered_count': count, 'ordered_count': ordered_count,
                         'independent_quaternion_integration': True},
        'full_polynomial': {'all_spinor_copies': 4, 'source_generators': 12, 'fine_generators': 12,
                            'candidate_monomials': 20**4, 'nonzero_monomials': len(full),
                            'counts_by_source_degree': degree_counts,
                            'absolute_coefficients_by_source_degree': {n: str(v) for n, v in degree_norms.items()},
                            'canonical_coefficient_sha256': polynomial_digest(full)},
        'logarithm': {'nonzero_monomials': len(logarithm), 'counts_by_source_degree': logcounts,
                      'absolute_coefficients_by_source_degree': {n: str(v) for n, v in lognorms.items()},
                      'canonical_coefficient_sha256': polynomial_digest(logarithm),
                      'difference_powers_supports': powers, 'seventh_power_zero': True,
                      'exponential_of_logarithm_restores_entire_polynomial': True,
                      'full_inverse_product_is_one': True},
        'fixed_radii': {'fine': '2', 'source': '1/24', 'difference_norm': str(remainder_norm),
                        'logarithm_norm': str(logarithm_norm), 'difference_below_one_quarter': True,
                        'logarithm_below_one_sixth': True, 'smaller_source_radius_logarithm_bound': '96 r_eta^2'},
        'all_generator_derivatives': {'first_derivatives': 24, 'nilpotent_derivative_checks': 24,
                                      'anticommuting_pairs': 276, 'coefficient_norm_checks': 24},
        'color_ward_identities': {'independent_source_rotations': 3, 'independent_fine_rotations': 3,
                                  'checked_for_complete_polynomial_and_logarithm': True},
        'negative_controls': {'unoriented_rotation_average_loses_cubic_coefficient': '-1',
                               'full_reflection_average_explicitly_compared': True,
                               'exponential_of_mean_source_exponent_loses_quadratic_coefficient': '-1/3',
                               'single_spinor_top_coefficient_retained': True},
        'limitations': ['actual interacting bare mass trajectory not proved',
                        'orbit-dependent marked source rows remain inside their original Haar integrals',
                        'actual induced Ward-frame and normalized-law bounds remain separate',
                        'original forest / normalized 81-path block not identified with centered October block']
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    result = certificate(base)
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    target = base / 'exact_original_haar_sources_certificate.json'
    if args.write:
        target.write_text(encoded)
    else:
        assert target.read_text() == encoded, 'certificate does not match exact recomputation'
    print(json.dumps({'status': 'passed', 'mode': 'write' if args.write else 'check',
                      'moments': result['haar_moments'], 'source_monomials': 10240,
                      'logarithm_monomials': 10239, 'fixed_radii': result['fixed_radii'],
                      'scientific_scope': result['claim']}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
