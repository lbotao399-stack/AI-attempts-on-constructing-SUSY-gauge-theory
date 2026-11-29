#!/usr/bin/env python3
"""Exact checks for full selected-link contractions; no physical center evaluation."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import factorial
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
ZERO = (0, 0, 0, 0)


def shifted(site, direction, sign, period):
    out = list(site)
    out[direction] = (out[direction] + sign) % period
    return tuple(out)


def leaf_selected_edges(site, path, period):
    selected = set()
    start = site
    for direction, sign in path:
        if sign < 0:
            site = shifted(site, direction, -1, period)
        if direction == 0 and sum(site[1:]) % 3 == 0:
            edge = site
            if edge in selected:
                selected.remove(edge)
            else:
                selected.add(edge)
        if sign > 0:
            site = shifted(site, direction, 1, period)
    assert site == start
    assert len(selected) <= 1
    return frozenset(selected)


def clover_paths(mu, nu):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def geometry():
    results = []
    for period in (6, 9, 36, 39):
        probe = set()
        for mu, nu in combinations(range(4), 2):
            for path in clover_paths(mu, nu):
                probe.add(leaf_selected_edges(ZERO, path, period))
        assert probe == {frozenset(), frozenset({ZERO}),
                         frozenset({(period - 1, 0, 0, 0)})}
        cut = period // 3
        c_sink = {frozenset()}
        all_sink = {frozenset()}
        # All temporal geometric leaves at the four original sink slabs.
        # Spatial leaves have empty selected temporal-edge set identically.
        for time in range(cut - 2, cut + 2):
            for spatial in product(range(period), repeat=3):
                site = (time,) + spatial
                for direction in (1, 2, 3):
                    edges = leaf_selected_edges(site,
                                               clover_paths(0, direction)[0],
                                               period)
                    all_sink.add(edges)
                    if time in (cut - 1, cut):
                        c_sink.add(edges)
        assert len(c_sink) == 1 + 2 * period**3 // 3
        assert len(all_sink) == 1 + 4 * period**3 // 3
        # Independent full four-path checks at all source sites on smaller periods.
        if period in (6, 9):
            from_paths = {frozenset()}
            for spatial in product(range(period), repeat=3):
                for direction in (1, 2, 3):
                    for path in clover_paths(0, direction):
                        from_paths.add(leaf_selected_edges((cut,) + spatial,
                                                         path, period))
            assert from_paths == c_sink
        if period >= 36:
            c_full = {p.symmetric_difference(s) for p in probe for s in c_sink}
            all_full = {p.symmetric_difference(s) for p in probe for s in all_sink}
            assert len(c_full) == 2 * period**3 + 3
            assert len(all_full) == 4 * period**3 + 3
        results.append({
            'period': period,
            'probe_patterns': len(probe),
            'c_sink_patterns': len(c_sink),
            'six_readout_sink_patterns': len(all_sink),
            'current_patterns_at_separated_cut': 2 * period**3 + 3 if period >= 36 else None,
            'six_readout_patterns_at_separated_cut': 4 * period**3 + 3 if period >= 36 else None,
        })
    return {'group': 'original_periodic_selected_clover_geometry', 'results': results}


def multiply(left, right):
    out = {}
    for e, c in left.items():
        for f, d in right.items():
            g = tuple(x + y for x, y in zip(e, f))
            out[g] = out.get(g, Fraction()) + c * d
    return {e: c for e, c in out.items() if c}


def haar(polynomial):
    total = Fraction()
    for e, c in polynomial.items():
        if any(x % 2 for x in e):
            continue
        k = sum(e) // 2
        moment = Fraction(1, 4**k * factorial(k + 1))
        for x in e:
            moment *= Fraction(factorial(x), factorial(x // 2))
        total += c * moment
    return total


def parity_haar_norms():
    # Six compatible original-star unit vectors from the preceding exact packet.
    vectors = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
               (0, 0, 0, 1), (-1, 0, 0, 0),
               (Fraction(1, 5), Fraction(2, 5), Fraction(2, 5), Fraction(4, 5)))
    assert all(sum(Fraction(x)**2 for x in v) == 1 for v in vectors)
    vector = tuple(sum(Fraction(v[i]) for v in vectors) for i in range(4))
    squared = sum(x*x for x in vector)
    assert squared == Fraction(36, 5)
    linear = {tuple(int(i == j) for i in range(4)): vector[j] for j in range(4)}
    powers = [{ZERO: Fraction(1)}]
    for _ in range(16):
        powers.append(multiply(powers[-1], linear))
    moments = [haar(p) for p in powers]
    records = []
    for degree in range(17):
        if degree % 2:
            assert moments[degree] == 0
            continue
        k = degree // 2
        expected_moment = squared**k * Fraction(factorial(2*k), 4**k * factorial(k) * factorial(k+1))
        assert moments[degree] == expected_moment
        for parity in (0, 1):
            complete_product = sum((Fraction(1, factorial(j) * factorial(degree-j))
                                    for j in range(degree+1)
                                    if j % 2 == parity and (degree-j) % 2 == parity), Fraction()) * moments[degree]
            radial = squared**k * Fraction(1, 2 * factorial(k) * factorial(k+1))
            if degree == 0:
                radial += Fraction((-1)**parity, 2)
            assert complete_product == radial
        records.append({'degree': degree, 'radial_half_coefficient': str(squared**k * Fraction(1, 2 * factorial(k) * factorial(k+1)))})
    return {'group': 'complete_even_and_odd_star_norms',
            'all_six_unit_staples_retained': True,
            'squared_staple_length': '36/5',
            'checked_series_through_degree': 16,
            'independent_quaternion_moments': records}


def bessel_interval(order, argument, terms=256):
    term = Fraction(argument, 2)**order / factorial(order)
    lower = Fraction()
    for k in range(terms):
        lower += term
        term *= Fraction(argument * argument, 4 * (k+1) * (k+order+1))
    ratio = Fraction(argument * argument, 4 * (terms+1) * (terms+order+1))
    assert ratio < 1
    return lower, lower + term / (1-ratio)


def rounded_interval(lower, upper):
    scale = 10**24
    lo = (lower * scale).numerator // (lower * scale).denominator
    hi = -((-((upper * scale).numerator)) // ((upper * scale).denominator))
    assert Fraction(lo, scale) <= lower <= upper <= Fraction(hi, scale)
    return {'lower_integer': lo, 'upper_integer': hi, 'denominator': scale}


def complete_polynomial_functionals():
    base_lower, base_upper = bessel_interval(1, 168)
    base_lower /= 84
    base_upper /= 84
    out = []
    for parity in (0, 1):
        low = high = Fraction()
        orders = list(range(1 + parity, 15, 2))
        for order in orders:
            l, u = bessel_interval(order, 84)
            low += (Fraction(order, 42) * l)**2
            high += (Fraction(order, 42) * u)**2
        denominator_lower = (base_lower + (-1)**parity)/2
        denominator_upper = (base_upper + (-1)**parity)/2
        ratio_lower = low / denominator_upper
        ratio_upper = high / denominator_lower
        assert ratio_upper < Fraction(1369, 1600)
        if parity == 0:
            assert ratio_upper < Fraction(81, 100)
        out.append({'source_parity': parity, 'all_character_labels': [n-1 for n in orders],
                    'fraction_squared': rounded_interval(ratio_lower, ratio_upper)})
    return {'group': 'complete_degree_thirteen_functionals', 'argument': 84,
            'series_terms': 256, 'both_complete_parities': out,
            'strict_common_squared_bound': '1369/1600'}


def constants():
    assert Fraction(1297,2593) < 1
    assert 1 + Fraction(144**2,8) == 2593
    assert 12 * (Fraction(6,5) + Fraction(5,36**104)) < 18
    assert 18 * Fraction(36**4,3) / 36**128 < Fraction(1,2)
    assert 36 * Fraction(36**4,3) / 36**128 < Fraction(1,2)
    assert 4 + 36 // 3 == 16
    assert 8 + 72 // 3 == 32
    assert Fraction(12,36**104) < Fraction(1,80)
    assert Fraction(37,40) + Fraction(1,80) == Fraction(15,16)
    assert Fraction(36**3,48) == 972 > 276
    log36_lower = 8 * (Fraction(1,3) + Fraction(1,81)) + Fraction(4,5)
    assert log36_lower == Fraction(1444,405) > Fraction(7,2)
    return {'group': 'uniform_trajectory_constants', 'all_masses': '|m| <= 1/2592',
            'all_periods': '3 divides N, N >= 36', 'fixed_cutoff': 'ceil(64 log N)-2',
            'complete_source_star_bound': '15/16',
            'scalar_budget_obstruction': '(15/16)^(N^4/3) < N^-276 < q_NJ'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    receipt = {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension',
        'human_operator': 'Li Botao',
        'input_commit': 'de25a119e610177b1b97456b57e6f7380c62cc61',
        'groups': [geometry(), parity_haar_norms(), complete_polynomial_functionals(), constants()],
        'physical_source_integrals_evaluated': 0,
        'actual_current_margin_proved': False,
        'actual_signed_error_lower_bound_claimed': False,
        'source_or_history_restriction_performed': False,
        'reviewed_score': '1011/25=40.44', 'new_completion_credit': 0,
        'proof_sha256': sha256((HERE / 'complete_selected_link_contractions.md').read_bytes()).hexdigest(),
        'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    output = HERE / 'complete_selected_link_contractions_receipt.json'
    if args.write_receipt:
        output.write_text(json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    else:
        assert json.loads(output.read_text()) == receipt
    print(json.dumps({'passed': True, 'exact_groups': len(receipt['groups']),
                      'physical_source_integrals_evaluated': 0, 'new_completion_credit': 0,
                      'parity_fractions': receipt['groups'][2]['both_complete_parities']}, sort_keys=True))


if __name__ == '__main__':
    main()
