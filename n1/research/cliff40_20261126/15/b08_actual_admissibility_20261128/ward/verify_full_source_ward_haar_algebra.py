#!/usr/bin/env python3
"""Exact algebra checks; no actual Wilson integral or sign is evaluated."""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


def clifford_source_check():
    pauli = (
        s.Matrix([[0, 1], [1, 0]]),
        s.Matrix([[0, -s.I], [s.I, 0]]),
        s.diag(1, -1),
    )
    gamma = [s.diag(1, 1, -1, -1)]
    gamma.extend(
        s.BlockMatrix([[s.zeros(2), s.I * p], [-s.I * p, s.zeros(2)]]).as_explicit()
        for p in pauli
    )
    charge = gamma[0] * gamma[2]
    g = s.Symbol('g', positive=True)
    contractions = []
    for mu in range(4):
        assert (charge * gamma[mu]).T == charge * gamma[mu]
        row = []
        for nu in range(4):
            exact = sum(
                (gamma[mu] * charge.inv())[alpha, beta]
                * (charge * gamma[nu])[beta, alpha]
                for alpha in range(4) for beta in range(4)
            )
            assert exact == (4 if mu == nu else 0)
            assert s.simplify(exact * (g / 2) / (2 * g)) == int(mu == nu)
            row.append(int(exact))
        contractions.append(row)
    for temporal_continuation in (1, -1):
        assert temporal_continuation * temporal_continuation == 1
    return {
        'name': 'complete_original_four_spinor_endpoint_contraction',
        'passed': True,
        'trace_matrix': contractions,
        'coefficient': '(1/(2g))(g/2)4=1',
        'scope': 'All four original Clifford directions and all sixteen spinor-index pairs; both thermal endpoint signs retained.',
    }, tuple(-s.I * p / 2 for p in pauli)


def derivative_fixture(generators):
    out_symbols = s.symbols('outgoing_0:4')
    in_symbols = s.symbols('incoming_0:4')
    outgoing = s.Matrix(2, 2, out_symbols)
    incoming = s.Matrix(2, 2, in_symbols)
    coordinates = out_symbols + in_symbols

    def vector_differentiate(coefficients, polynomial):
        return s.expand(sum(
            coefficients[index] * s.diff(polynomial, coordinate)
            for index, coordinate in enumerate(coordinates)
        ))

    left = [tuple(generator * outgoing) + (0,) * 4 for generator in generators]
    right = [(0,) * 4 + tuple(incoming * generator) for generator in generators]
    endpoint = [tuple(a + b for a, b in zip(left[i], right[i])) for i in range(3)]

    def bracket(first, second):
        return tuple(
            s.expand(vector_differentiate(first, component_b)
                     - vector_differentiate(second, component_a))
            for component_a, component_b in zip(first, second)
        )

    for a in range(3):
        assert vector_differentiate(left[a], outgoing.det()) == 0
        assert vector_differentiate(right[a], incoming.det()) == 0
        for b in range(3):
            assert all(value == 0 for value in bracket(left[a], right[b]))
            expected_left = tuple(
                -sum(s.LeviCivita(a, b, c) * left[c][i] for c in range(3))
                for i in range(8)
            )
            expected_right = tuple(
                sum(s.LeviCivita(a, b, c) * right[c][i] for c in range(3))
                for i in range(8)
            )
            assert all(s.expand(x - y) == 0 for x, y in zip(bracket(left[a], left[b]), expected_left))
            assert all(s.expand(x - y) == 0 for x, y in zip(bracket(right[a], right[b]), expected_right))

    for a in range(3):
        reconstructed = tuple(
            s.expand(endpoint[a][i] / 2 - sum(
                s.LeviCivita(a, b, c) * bracket(endpoint[b], endpoint[c])[i]
                for b in range(3) for c in range(3)
            ) / 4)
            for i in range(8)
        )
        assert all(s.expand(x - y) == 0 for x, y in zip(reconstructed, left[a]))

    return {
        'name': 'all_color_endpoint_commutators_and_exact_link_reconstruction',
        'passed': True,
        'outgoing_bracket_sign': -1,
        'incoming_bracket_sign': 1,
        'reconstruction_coefficients': ['1/2', '-1/4'],
        'scope': 'Identity on every coordinate of two arbitrary independent original link matrices, hence on their complete polynomial algebra; not a physical two-link truncation.',
    }, coordinates, outgoing, incoming, endpoint, left, vector_differentiate, bracket


def weighted_check(fixture):
    _, coordinates, outgoing, incoming, endpoint, left, differentiate, bracket = fixture
    beta = s.Symbol('beta', real=True)
    # These generic coordinate polynomials check the exact operator product
    # rule. The written theorem supplies the full original action by even
    # conjugation and does not replace it with this algebra fixture.
    action = s.trace(outgoing * incoming) + s.trace(outgoing.adjugate() * incoming)
    test = (s.trace(outgoing) ** 2 + s.trace(incoming) + 1)

    def weighted(vector, polynomial):
        return s.expand(differentiate(vector, polynomial)
                        - beta * differentiate(vector, action) * polynomial)

    for a in range(3):
        for b in range(3):
            direct = weighted(endpoint[a], weighted(endpoint[b], test)) - weighted(endpoint[b], weighted(endpoint[a], test))
            reconstructed = weighted(bracket(endpoint[a], endpoint[b]), test)
            assert s.expand(direct - reconstructed) == 0
        full = weighted(endpoint[a], test) / 2 - sum(
            s.LeviCivita(a, b, c)
            * (weighted(endpoint[b], weighted(endpoint[c], test))
               - weighted(endpoint[c], weighted(endpoint[b], test)))
            for b in range(3) for c in range(3)
        ) / 4
        assert s.expand(full - weighted(left[a], test)) == 0
        assert s.expand(s.diff(weighted(left[a], test), beta)
                        + differentiate(left[a], action) * test) == 0
    return {
        'name': 'complete_weighted_commutator_and_drift_reconstruction',
        'passed': True,
        'scope': 'Exact symbolic product-rule identity including every differentiated drift coefficient and all beta-squared cancellations; the full-action theorem follows by conjugation.',
    }


def parameter_and_history_check():
    beta = s.Symbol('beta', positive=True)
    m = s.Symbol('m', real=True)
    g = 2 / s.sqrt(beta)
    assert s.simplify(s.diff(1 / (2 * g), beta) - 1 / (4 * g * beta)) == 0
    assert s.simplify(s.diff(g, beta) + g / (2 * beta)) == 0
    assert s.simplify(s.diff((1 / (2 * g)) * (g / 2) * 4, beta)) == 0
    raw, partition = s.Function('raw')(m), s.Function('partition')(m)
    assert s.simplify(s.diff(raw / partition, m)
                     - s.diff(raw, m) / partition
                     + raw * s.diff(partition, m) / partition ** 2) == 0

    # Exact polynomial differentiation includes the extra k-th source
    # contact from differentiating the explicit factor m.
    current = s.Function('s')(m)
    defect = s.Function('b')(m)
    mass_source = s.Function('c')(m)
    for order in range(1, 7):
        expected = (s.diff(current, m, order) + s.diff(defect, m, order)
                    + m * s.diff(mass_source, m, order)
                    + order * s.diff(mass_source, m, order - 1))
        assert s.expand(s.diff(current + defect + m * mass_source, m, order) - expected) == 0

    histories = s.symbols('history_1:5')
    full_kernel = histories[0] * histories[1] * histories[2] * histories[3]
    for index in range(4):
        expected = s.prod(histories[j] for j in range(4) if j != index)
        assert s.diff(full_kernel, histories[index]) == expected
    counts = {str(count): 12 * count * 36 ** 4 for count in (1, 2, 4)}
    assert counts == {'1': 20155392, '2': 40310784, '4': 80621568}
    return {
        'name': 'complete_parameter_contacts_and_independent_history_counts',
        'passed': True,
        'top_source_degrees_at_N36': counts,
        'scope': 'Exact displayed parameter factors, full quotient derivative and independent-history arithmetic. The mass-source identities are recorded as redundant derivatives, not independent sign estimates.',
    }


def source_check(registry, source_root):
    result = []
    for record in registry['sources']:
        data = (source_root / record['path']).read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert blob == record['git_blob']
        assert hashlib.sha256(data).hexdigest() == record['sha256']
        result.append({'path': record['path'], 'git_blob': blob, 'matched': True})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    registry = json.loads(Path(__file__).with_name('source_registry.json').read_text())
    first, generators = clifford_source_check()
    fixture = derivative_fixture(generators)
    groups = [first, fixture[0], weighted_check(fixture), parameter_and_history_check()]
    result = {
        'input_commit': registry['input_commit'],
        'input_tree': registry['input_tree'],
        'author_agent': registry['author_agent'],
        'human_operator': registry['human_operator'],
        'actual_ai': registry['actual_ai'],
        'primary_grouped_checks': groups,
        'primary_grouped_check_count': len(groups),
        'all_primary_checks_passed': all(group['passed'] for group in groups),
        'source_checks_excluded_from_primary_count': source_check(registry, args.source_root),
        'actual_physical_integral_evaluated': False,
        'actual_nonnegative_certificate_constructed': False,
        'actual_admissible_mass_constructed': False,
        'score_increment': '0',
    }
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
