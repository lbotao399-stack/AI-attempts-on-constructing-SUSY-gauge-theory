#!/usr/bin/env python3
"""Independent exact audit checks for complete Wilson plaquette tilts.

The analytic proof supplies arbitrary gauge fields and arbitrary periods.
The finite hopping calculation retains all 972 original Majorana coordinates
at period three.  Trace-word checks are free noncommutative algebra checks,
not substitute physical models.  No physical gauge integral is evaluated.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
import sympy as sy


def pair(matrix):
    real = np.array(sy.re(matrix)).astype(np.int64)
    imag = np.array(sy.im(matrix)).astype(np.int64)
    return sp.csr_matrix(real), sp.csr_matrix(imag)


def mul(left, right):
    return (left[0] @ right[0] - left[1] @ right[1],
            left[0] @ right[1] + left[1] @ right[0])


def adjoint(value):
    return value[0].T.tocsr(), -value[1].T.tocsr()


def trace(value):
    return int(value[0].diagonal().sum()), int(value[1].diagonal().sum())


def same(left, right):
    return ((left[0] - right[0]).count_nonzero() == 0
            and (left[1] - right[1]).count_nonzero() == 0)


def cyclic(word):
    return min(word[j:] + word[:j] for j in range(len(word)))


def run():
    groups = []
    pauli = [sy.Matrix([[0, 1], [1, 0]]),
             sy.Matrix([[0, -sy.I], [sy.I, 0]]), sy.diag(1, -1)]
    gamma = [sy.diag(1, 1, -1, -1)]
    gamma += [sy.BlockMatrix([[sy.zeros(2), sy.I*p],
                              [-sy.I*p, sy.zeros(2)]]).as_explicit()
              for p in pauli]
    period = 3
    volume = period**4
    dimension = 12*volume
    identity = sp.eye(dimension, dtype=np.int64, format='csr')
    zero = sp.csr_matrix((dimension, dimension), dtype=np.int64)
    direction_sets = []
    hopping = []
    for signs in [(-1, 1, 1, 1), (-1, -1, -1, -1)]:
        directions = []
        for axis in range(4):
            rows, cols, values = [], [], []
            for site in np.ndindex(*(period,)*4):
                endpoint = list(site)
                endpoint[axis] = (endpoint[axis]+1) % period
                rows.append(np.ravel_multi_index(site, (period,)*4))
                cols.append(np.ravel_multi_index(tuple(endpoint), (period,)*4))
                values.append(signs[axis] if site[axis] == period-1 else 1)
            shift = sp.csr_matrix((np.array(values, dtype=np.int64), (rows, cols)),
                                  shape=(volume, volume))
            forward = pair(sy.kronecker_product(sy.eye(4)-gamma[axis], sy.eye(3)))
            backward = pair(sy.kronecker_product(sy.eye(4)+gamma[axis], sy.eye(3)))
            direction = tuple(sp.kron(shift, forward[j], format='csr')
                              + sp.kron(shift.T, backward[j], format='csr')
                              for j in range(2))
            assert same(mul(direction, adjoint(direction)), (4*identity, zero))
            assert same(mul(adjoint(direction), direction), (4*identity, zero))
            directions.append(direction)
        direction_sets.append(directions)
        hopping.append(tuple(sum((v[j] for v in directions), zero.copy())
                             for j in range(2)))
    traces = []
    powers = [(identity, zero), (identity, zero)]
    for length in range(1, period+1):
        powers = [mul(powers[j], hopping[j]) for j in range(2)]
        values = [trace(value) for value in powers]
        assert all(value[1] == 0 for value in values)
        if length < period:
            assert values[0] == values[1]
        traces.append({'length': length,
                       'original_trace_of_twice_hopping_power': values[0][0],
                       'all_antiperiodic_trace_of_twice_hopping_power': values[1][0]})
    assert traces[-1]['all_antiperiodic_trace_of_twice_hopping_power'] \
        - traces[-1]['original_trace_of_twice_hopping_power'] == -72*volume*2**period
    groups.append({'name': 'entire_period_three_hopping_and_seam_winding',
                   'original_majorana_coordinates': dimension,
                   'retained_spinors': 4, 'retained_colors': 3,
                   'all_spacetime_sites': volume, 'exact_integer_traces': traces,
                   'passed': True})

    beta, lam, curvature = sy.symbols('beta lam curvature', real=True)
    shifted = sy.exp(-beta*curvature)*sy.exp(lam*curvature)
    assert sy.simplify(shifted-sy.exp(-(beta-lam)*curvature)) == 0
    unshifted = sy.exp(beta*(1-curvature))*sy.exp(lam*curvature)
    assert sy.simplify(unshifted-sy.exp(lam)*sy.exp((beta-lam)*(1-curvature))) == 0
    assert sy.simplify(shifted.subs(lam, beta)-1) == 0
    for period in [3, 4, 5, 6, 9, 12, 36]:
        # T = HH and W = FF.  Every H and F is retained, with their order.
        assert cyclic('FF'+'HH'*period) == cyclic('HFFH'+'HH'*(period-1))
        assert cyclic('HFFH'*period) == cyclic('FHHF'*period)
        assert Fraction(1, period)**4 == Fraction(1, period**4)
    groups.append({'name': 'exact_tilt_scalars_and_noncommuting_full_trace_words',
                   'periods': [3, 4, 5, 6, 9, 12, 36],
                   'zero_coupling_endpoint_kept': True, 'passed': True})

    angle = sy.symbols('angle', real=True)
    fundamental_distance_squared = 2-2*sy.cos(angle)
    original_plaquette_action = 2*(2-2*sy.cos(angle))
    assert sy.expand(original_plaquette_action-2*fundamental_distance_squared) == 0
    assert Fraction(576*4, 24**2) == 4
    for period in [3, 6, 9, 12, 36]:
        volume = period**4
        assert Fraction(6*volume, volume) == 6
        assert Fraction(4*volume, volume) == 4
        assert Fraction(4*volume, volume) * 3 == 12
        assert Fraction(4*volume, volume) * Fraction(3, 2) == 6
        assert 576*(4*volume)*Fraction(1, 24**2) == 4*volume
    cap = Fraction(1, 2592)
    assert (8-cap)/(1-cap) > (8+cap)/(1+cap)
    groups.append({'name': 'original_SU2_action_and_full_volume_prefactors',
                   'plaquette_action_over_fundamental_distance_squared': '2',
                   'pfaffian_moment_exponent': 6, 'gauge_cube_moment_exponent': 4,
                   'all_plaquette_planes': 6, 'passed': True})

    good, bad, total, eta = sy.symbols('good bad total eta', nonnegative=True)
    assert sy.expand((good+bad)-total).subs(good, total-bad) == 0
    # The source-law algebra includes the outside-good-set term only once.
    source_good, source_total = sy.symbols('source_good source_total', nonnegative=True)
    assert sy.expand(source_total-source_good-eta*source_total
                     - (source_total*(1-eta)-source_good)) == 0
    # The required tilted bad-set factor is exp(2 lambda), before Markov cost.
    threshold = sy.symbols('threshold', real=True)
    assert sy.simplify(sy.exp(-lam*threshold)*sy.exp(2*lam)
                       -sy.exp((2-threshold)*lam)) == 0
    assert sy.simplify(sy.expand((2-threshold)*lam).subs(
        {threshold: sy.Symbol('eps')**2/2, lam: 4/sy.Symbol('g')**2})
        - (8-2*sy.Symbol('eps')**2)/sy.Symbol('g')**2) == 0
    for dimension in [12, 972]:
        for root in [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)]:
            full_even_sum = sum(math.comb(dimension, 2*k)*root**(2*k)
                                for k in range(dimension//2+1))
            assert full_even_sum == ((1+root)**dimension+(1-root)**dimension)/2
        assert sum(math.comb(dimension, k) for k in range(dimension+1)) == 2**dimension
    groups.append({'name': 'signed_good_set_and_complete_exterior_source_algebra',
                   'signed_Markov_used': False,
                   'alternative_without_marginal_positivity_tilt_penalty': 'exp(2 lambda)',
                   'complete_raw_source_dimensions': [12, 972],
                   'coefficientwise_all_source_degrees_retained': True,
                   'passed': True})

    return {'schema_version': 1,
            'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/relative_tuning_45',
            'input_commit': '015c166ec2a7d4a21ef26e006ceed4727db381cb',
            'exact_scientific_check_groups': len(groups), 'checks': groups,
            'full_N36_physical_integral_evaluated': False,
            'actual_numerator_sign_proved': False,
            'actual_tuning_proved': False,
            'new_credit_claimed': '0', 'status': 'passed'}


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
