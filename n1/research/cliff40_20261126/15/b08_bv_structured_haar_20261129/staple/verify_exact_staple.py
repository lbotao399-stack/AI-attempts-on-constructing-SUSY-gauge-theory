#!/usr/bin/env python3
"""Exact finite checks for the complete-polynomial staple identity.

Default is read-only. --write-certificate records the executed checks.
No physical N=36 source integral or tuned family is computed.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
counts = defaultdict(int)


def check(group, condition):
    counts[group] += 1
    assert condition, (group, counts[group])


def compositions(total, slots=4):
    if slots == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, slots - 1):
                yield (first,) + rest


def moment(powers):
    if any(a % 2 for a in powers):
        return Fraction(0)
    halves = tuple(a // 2 for a in powers)
    value = Fraction(1, 4 ** sum(halves) * factorial(sum(halves) + 1))
    for a, k in zip(powers, halves):
        value *= Fraction(factorial(a), factorial(k))
    return value


def pairing_count(powers):
    value = 1
    for a in powers:
        if a % 2:
            return 0
        for k in range(1, a, 2):
            value *= k
    return value


def partial_pairings(slots):
    if not slots:
        yield (), ()
        return
    first, rest = slots[0], slots[1:]
    for pairs, singles in partial_pairings(rest):
        yield pairs, (first,) + singles
    for i, partner in enumerate(rest):
        for pairs, singles in partial_pairings(rest[:i] + rest[i + 1:]):
            yield ((first, partner),) + pairs, singles


def tilted_tensor_series(indices, degree):
    out = defaultdict(Fraction)
    for pairs, singles in partial_pairings(tuple(range(len(indices)))):
        if any(indices[i] != indices[j] for i, j in pairs):
            continue
        base = tuple(sum(indices[i] == a for i in singles) for a in range(4))
        radial = len(indices) - len(pairs)
        for k in range((degree - len(singles)) // 2 + 1):
            coefficient = Fraction(1, 2 ** radial * 4 ** k * factorial(k + radial + 1))
            for halves in compositions(k):
                powers = tuple(base[a] + 2 * halves[a] for a in range(4))
                value = coefficient
                for h in halves:
                    value /= factorial(h)
                out[powers] += value
    return dict(out)


def polynomial_integral(polynomial, variables):
    import sympy as sp
    return sum((coefficient * sp.Rational(moment(powers).numerator,
                  moment(powers).denominator)
                for powers, coefficient in sp.Poly(polynomial, *variables).terms()), sp.S.Zero)


def logarithm_interval(integer, terms=32):
    z = Fraction(integer - 1, integer + 1)
    lower = sum((2 * z ** (2 * k + 1) / (2 * k + 1)
                 for k in range(terms)), Fraction(0))
    upper = lower + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, upper


def run():
    import sympy as sp
    # The finite enumerations validate the incidence convention; the proof
    # supplies uniformity for every N divisible by three.
    for n in (3, 6):
        selected = {x for x in product(range(n), repeat=4) if sum(x[1:]) % 3 == 0}
        check('periodic_independent_batch', len(selected) == n ** 4 // 3)
        incident = 0
        for x in product(range(n), repeat=4):
            for direction in (1, 2, 3):
                neighbour = list(x)
                neighbour[direction] = (neighbour[direction] + 1) % n
                occupancy = int(x in selected) + int(tuple(neighbour) in selected)
                check('periodic_independent_batch', occupancy <= 1)
                incident += occupancy
        check('periodic_independent_batch', incident == 2 * n ** 4)
    check('periodic_independent_batch', (36 ** 4 // 3, 2 * 36 ** 4, 4 * 36 ** 4)
          == (559872, 3359232, 6718464))

    for total in range(14):
        for halves in compositions(total):
            powers = tuple(2 * k for k in halves)
            from_pairings = Fraction(pairing_count(powers), 2 ** total * factorial(total + 1))
            check('zero_staple_tensor', from_pairings == moment(powers))
    for odd in (1, 3, 13, 25):
        check('zero_staple_tensor', moment((odd, 0, 0, 0)) == 0)

    index_lists = [(), (0,), (3,), (0, 0), (0, 1), (1, 1, 2),
                   (0, 0, 1, 1), (0, 1, 2, 3), (1, 1, 1, 1, 2),
                   (0, 0, 1, 1, 2, 3), (3,) * 6]
    for indices in index_lists:
        actual = tilted_tensor_series(indices, 6)
        source_power = tuple(indices.count(a) for a in range(4))
        for degree in range(7):
            for powers in compositions(degree):
                direct = moment(tuple(source_power[a] + powers[a] for a in range(4)))
                for p in powers:
                    direct /= factorial(p)
                check('tilted_tensor_and_contacts', actual.get(powers, Fraction(0)) == direct)

    q = sp.symbols('q0:4', real=True)
    source = 3 + 2 * q[0] - q[1] * q[2] + 5 * q[3] ** 4 - 7 * q[0] ** 2 * q[1]
    exponent = q[0] + 2 * q[1] - q[2]
    tangent_vectors = [(q[1], -q[0], -q[3], q[2]),
                       (q[2], q[3], -q[0], -q[1]),
                       (q[3], -q[2], q[1], -q[0])]
    for tangent in tangent_vectors:
        derivative_source = sum(tangent[i] * sp.diff(source, q[i]) / 2 for i in range(4))
        derivative_exponent = sum(tangent[i] * sp.diff(exponent, q[i]) / 2 for i in range(4))
        for order in range(9):
            contact = derivative_source * exponent ** order / factorial(order)
            if order:
                contact += source * derivative_exponent * exponent ** (order - 1) / factorial(order - 1)
            check('tilted_tensor_and_contacts', polynomial_integral(sp.expand(contact), q) == 0)

    lo2, hi2 = logarithm_interval(2)
    lo3, hi3 = logarithm_interval(3)
    check('certified_radial_interval', 48 * (hi2 + hi3) < 87)
    cutoff = 192
    ratio = Fraction(87 ** 2, 4 * (cutoff + 2) * (cutoff + 3))
    tail = Fraction(87 ** 2, 4) ** (cutoff + 1) / factorial(cutoff + 1) / factorial(cutoff + 2) / (1 - ratio)
    check('certified_radial_interval', ratio == Fraction(2523, 50440))
    check('certified_radial_interval', tail < Fraction(1, 2 ** 250))
    for order in range(33):
        derivative_ratio = Fraction(87 ** 2, 4 * (cutoff + 2) * (cutoff + order + 3))
        derivative_tail = Fraction(87 ** 2, 4) ** (cutoff + 1) / (
            2 ** order * factorial(cutoff + 1) * factorial(cutoff + order + 2)) / (1 - derivative_ratio)
        check('certified_radial_interval', derivative_tail <= tail)

    return {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root',
        'input_commit': '0325a3c896573496f97788d120467392999c42d0',
        'groups': dict(counts), 'group_count': len(counts),
        'internal_assertions': sum(counts.values()),
        'N36_exact_batch_counts': {'integrated_links': 559872, 'incident_plaquettes': 3359232,
                                   'remaining_plaquettes': 6718464},
        'radial_interval': {'N': 36, 'radius_upper': 87, 'last_included_series_order': 192,
                            'consecutive_tail_ratio_upper': str(ratio),
                            'scalar_tail_strictly_below': '1/2^250', 'radial_orders_checked': 33},
        'actual_physical_signed_centers_computed': 0,
        'actual_physical_Haar_bilinears_computed': 0,
        'normalized_physical_error_certified': False,
        'tuned_family_obtained': False,
        'proof_sha256': sha256((HERE / 'exact_independent_link_integration.md').read_bytes()).hexdigest(),
        'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-certificate', action='store_true')
    args = parser.parse_args()
    result = run()
    target = HERE / 'exact_staple_certificate.json'
    if args.write_certificate:
        target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    else:
        assert json.loads(target.read_text()) == result, 'receipt differs from executed checks'
    print(json.dumps(result, sort_keys=True))
