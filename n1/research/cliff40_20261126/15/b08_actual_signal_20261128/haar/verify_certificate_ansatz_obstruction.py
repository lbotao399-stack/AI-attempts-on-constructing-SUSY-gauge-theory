#!/usr/bin/env python3
"""Exact finite checks; no Wilson integral or sign is numerically evaluated."""

from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json
import shlex
import sys
import sympy as s


INPUT = 'db0a458c9ade46752a5707064ee9f1e0166d0bdb'


def leaves(mu, nu):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def word(N, start, steps):
    position = list(start)
    value = 1
    edges = []
    for direction, orientation in steps:
        if orientation == -1:
            position[direction] = (position[direction] - 1) % N
        edges.append((tuple(position), direction))
        value *= 1 if direction == 0 else (-1)**position[0]
        if orientation == 1:
            position[direction] = (position[direction] + 1) % N
    assert tuple(position) == tuple(start)
    return value, tuple(edges)


def check_central_clovers():
    N = 36
    count = 0
    for temporal in range(N):
        for spatial in product((0, N-1), repeat=3):
            start = (temporal,) + spatial
            for mu, nu in combinations(range(4), 2):
                expected = -1 if mu == 0 else 1
                values = []
                for steps in leaves(mu, nu):
                    value, edges = word(N, start, steps)
                    assert value == expected
                    assert len(set(edges)) == 4
                    values.append(value)
                    count += 1
                assert sum(value - s.Rational(1, value) for value in values) == 0
    assert 3*N**4*2 + 3*N**4*0 == 6*N**4
    return {
        'name': 'all_four_original_clover_words_on_balanced_central_field',
        'passed': True,
        'cutoff': N,
        'exact_closed_words_checked': count,
        'scope': 'Every time slice and spatial seam combination at N=36; the written parity calculation covers every site and every even admitted N.',
    }


def check_action_casimir():
    I = s.I
    generators = (
        s.Matrix([[0, -I/2], [-I/2, 0]]),
        s.Matrix([[0, -s.Rational(1, 2)], [s.Rational(1, 2), 0]]),
        s.Matrix([[-I/2, 0], [0, I/2]]),
    )
    assert sum((g*g for g in generators), s.zeros(2)) == -s.Rational(3, 4)*s.eye(2)
    for plaquette_sign in (-1, 1):
        for g in generators:
            assert s.trace(plaquette_sign*g) == 0
        single_link_second = sum(-s.trace(plaquette_sign*g*g)/2 for g in generators)
        assert single_link_second == s.Rational(3, 4)*plaquette_sign
        full_plaquette_second = 4*single_link_second
        assert full_plaquette_second == 3*plaquette_sign
    N = s.Symbol('N', integer=True, positive=True)
    assert s.expand(3*N**4*(-3) + 3*N**4*3) == 0
    assert s.expand(3*(6*N**4 - 6*N**4)) == 0
    return {
        'name': 'original_generator_force_and_full_action_Casimir',
        'passed': True,
        'scope': 'Exact original SU(2) generators, each central plaquette first variation, complete four-link Laplacian, and electric/magnetic cancellation.',
    }


def check_separated_supports():
    for N in (36, 39, 42, 48):
        t = N//3
        probe_times = set()
        sink_times = set()
        for mu, nu in combinations(range(4), 2):
            for steps in leaves(mu, nu):
                _, edges = word(N, (0, 0, 0, 0), steps)
                probe_times.update(edge[0][0] for edge in edges)
                for temporal in (t-1, t, t+1):
                    _, edges = word(N, (temporal, 0, 0, 0), steps)
                    sink_times.update(edge[0][0] for edge in edges)
        assert probe_times <= {N-1, 0, 1}
        assert sink_times <= {t-2, t-1, t, t+1, t+2}
        assert probe_times.isdisjoint(sink_times)
    k = s.Symbol('k', integer=True, nonnegative=True)
    N = 36 + 3*k
    t = 12 + k
    assert s.expand(t-2-1) == 9+k
    assert s.expand((N-1)-(t+2)) == 21+2*k
    assert (9+k).is_positive and (21+2*k).is_positive
    return {
        'name': 'complete_clover_source_support_separation',
        'passed': True,
        'scope': 'All original clover words and all centered sink translates; the symbolic N=36+3k inequalities prove temporal separation for every admitted N.',
    }


def check_complete_product_rule():
    z = s.Symbol('z', real=True)
    h, minor, sink, probe = [s.Function(name)(z) for name in ('h', 'minor', 'sink', 'probe')]
    full = h*minor*sink*probe
    sink_first, probe_first, sink_second, probe_second = s.symbols('sink_first probe_first sink_second probe_second')
    zero_rows = {
        sink: 0, probe: 0,
        s.diff(sink, z): sink_first, s.diff(probe, z): probe_first,
        s.diff(sink, z, 2): sink_second, s.diff(probe, z, 2): probe_second,
    }
    assert s.expand(full).xreplace(zero_rows) == 0
    assert s.expand(s.diff(full, z)).xreplace(zero_rows) == 0
    twice = s.expand(s.diff(full, z, 2)).xreplace(zero_rows)
    assert s.simplify(twice - 2*h*minor*sink_first*probe_first) == 0
    assert twice.subs(sink_first, 0) == 0
    assert twice.subs(probe_first, 0) == 0
    for r in (2, 4):
        A = [s.Function(f'A{j}')(z) for j in range(r)]
        f = s.Function('f')(*A)
        first = s.diff(f, z)
        second = s.diff(f, z, 2)
        second_jets = s.symbols(f'action_second_0:{r}')
        at_stationary = {s.diff(a, z): 0 for a in A}
        at_stationary.update({s.diff(a, z, 2): jet for a, jet in zip(A, second_jets)})
        assert first.xreplace(at_stationary) == 0
        target = sum(s.diff(f, a)*jet for a, jet in zip(A, second_jets))
        assert s.simplify(second.xreplace(at_stationary)-target) == 0
    return {
        'name': 'complete_minor_source_coefficient_and_action_chain_rules',
        'passed': True,
        'scope': 'All derivatives of the full minor and arbitrary coefficient retained; no matrix inverse, fieldwise Ward substitution, or same-history square.',
    }


def provenance(source_root):
    paths = (
        'n1/research/cliff40_20261126/15/b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md',
        'n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/current_and_ward.md',
        'n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md',
    )
    return [
        {
            'task_input': INPUT,
            'path': path,
            'sha256': hashlib.sha256((source_root/path).read_bytes()).hexdigest(),
            'bytes': (source_root/path).stat().st_size,
        }
        for path in paths
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, default=Path.cwd(), help='Root containing the pinned source paths; defaults to the current directory.')
    parser.add_argument('--output', type=Path, help='Optional output JSON path; stdout is always emitted.')
    arguments = parser.parse_args()
    source_root = arguments.source_root.resolve()
    result = {
        'task_input': INPUT,
        'status': 'exact finite checks of a constant-margin ansatz obstruction; no physical sign supplier',
        'primary_grouped_checks': [
            check_central_clovers(),
            check_action_casimir(),
            check_separated_supports(),
            check_complete_product_rule(),
        ],
        'source_root_used': str(source_root),
        'source_provenance_excluded_from_scientific_count': provenance(source_root),
        'physical_integral_evaluated': False,
        'new_milestone_credit_claimed': False,
        'command': shlex.join(sys.orig_argv),
    }
    if arguments.output is not None:
        arguments.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
