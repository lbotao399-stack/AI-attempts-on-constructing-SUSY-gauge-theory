#!/usr/bin/env python3
"""Independent finite review checks; not a physical integration."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sympy as sp


generators = [
    sp.Matrix([[0, -sp.I / 2], [-sp.I / 2, 0]]),
    sp.Matrix([[0, -sp.Rational(1, 2)], [sp.Rational(1, 2), 0]]),
    sp.Matrix([[-sp.I / 2, 0], [0, sp.I / 2]]),
]
assert all(sp.trace(g) == 0 for g in generators)
assert all(g * g == -sp.eye(2) / 4 for g in generators)
assert sum((g * g for g in generators), sp.zeros(2)) == -3 * sp.eye(2) / 4
matrix = sp.Matrix(2, 2, sp.symbols('v0:4'))
left = sum((sp.trace(g * g * matrix) for g in generators), sp.S.Zero)
assert sp.expand(left + 3 * sp.trace(matrix) / 4) == 0
assert sp.expand(-sp.Rational(1, 2) * 4 * left - 3 * sp.trace(matrix) / 2) == 0


def words(mu, nu):
    return [
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    ]


def walk(period, start_time, word):
    position = [start_time, 0, 0, 0]
    product = 1
    time_anchors = set()
    for direction, orientation in word:
        if orientation < 0:
            position[direction] = (position[direction] - 1) % period
        # The inverse of a central sign is the same sign.
        product *= 1 if direction == 0 else (-1) ** position[0]
        time_anchors.add(position[0])
        if orientation > 0:
            position[direction] = (position[direction] + 1) % period
    assert position == [start_time, 0, 0, 0]
    return product, time_anchors


finite_records = []
for period in (36, 42):
    assert period % 6 == 0
    signs = {}
    examined_words = 0
    for time in range(period):
        for mu, nu in combinations(range(4), 2):
            signs[time, mu, nu] = []
            for word in words(mu, nu):
                sign, _ = walk(period, time, word)
                assert sign == (-1 if mu == 0 else 1)
                assert Fraction(sign) - Fraction(1, sign) == 0
                signs[time, mu, nu].append(sign)
                examined_words += 1
    action_per_spatial_site = sum(1 - values[0] for values in signs.values())
    casimir_per_spatial_site = sum(3 * values[0] for values in signs.values())
    assert action_per_spatial_site * period**3 == 6 * period**4
    assert casimir_per_spatial_site == 0
    probe = set()
    sink = set()
    for mu, nu in combinations(range(4), 2):
        for word in words(mu, nu):
            probe.update(walk(period, 0, word)[1])
            for shift in (-1, 0, 1):
                sink.update(walk(period, period // 3 + shift, word)[1])
    assert not (probe & sink)
    assert probe <= {period - 1, 0, 1}
    assert sink <= set(range(period // 3 - 2, period // 3 + 3))
    finite_records.append({
        'period': period,
        'original_clover_words_examined': examined_words,
        'spatial_translation_invariance_used': True,
        'action': 6 * period**4,
        'total_action_laplacian': 0,
        'probe_time_anchors': sorted(probe),
        'sink_time_anchors': sorted(sink),
        'time_anchor_sets_disjoint': True,
    })

receipt = {
    'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/scope_454',
    'status': 'passed',
    'method': 'Independent literal four-word clover walk and generator Casimir calculation',
    'new_primary_scientific_groups': 0,
    'review_only': True,
    'finite_records': finite_records,
    'all_period_claim_depends_on_written_proof': True,
    'arbitrary_corrector_claim_depends_on_written_product_and_chain_rules': True,
    'complete_physical_fermion_or_gauge_integral_evaluated': False,
    'physical_numerator_sign_certified': False,
}
target = Path(__file__).with_name('obstruction_independent_replay.json')
target.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
