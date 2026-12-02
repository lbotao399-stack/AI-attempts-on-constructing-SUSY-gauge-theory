"""Exact complete compact test of the signed propagated-current bound.

All spatial modes, full compact zero modes, both fermion/photon thermal
orientations and both original spinor readings remain. This tests the
ordered leading coefficient, not the interacting logarithmic ray.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import hashlib
import json
from math import factorial, prod
from pathlib import Path
import runpy

def full_compact_moments(period, source, lag):
    assert period >= 36 and period % 3 == 0
    interval = source['Interval']
    pi = source['PI']
    sine = source['sine_first_quadrant']
    assert 2 <= lag <= period - 2
    shifts = []
    for mode in range(period // 2 + 1):
        if mode == 0:
            shifts.append(interval(0))
        elif 2 * mode == period:
            shifts.append(interval(2))
        else:
            value = sine(pi * mode / period)
            shifts.append(2 * value * value)
    # full, derivative full, derivative mixed, derivative squared,
    # electric square, magnetic square, electric-magnetic mixed.
    moments = [[interval(0) for _ in range(14)] for _ in range(2)]
    total_modes = 0
    for modes in combinations_with_replacement(range(len(shifts)), 3):
        multiplicity = factorial(3) // prod(factorial(n) for n in Counter(modes).values())
        multiplicity *= prod(1 if k == 0 or 2*k == period else 2 for k in modes)
        total_modes += multiplicity
        if modes == (0, 0, 0):
            zero = [3 * interval(Fraction(1, 2)) ** (length-1) /
                    (period * (1 + interval(Fraction(1, 2)) ** period))
                    for length in (lag, period-lag)]
            for spin_index, sigma in enumerate((1, -1)):
                electric = 2 * zero[spin_index] / 3
                magnetic = zero[1-spin_index] / 3
                moments[spin_index][0] += electric + magnetic
                moments[spin_index][1] += -sigma * Fraction(3, 4) * (electric - magnetic)
                moments[spin_index][2] += -sigma * Fraction(3, 4) * electric
                moments[spin_index][3] += Fraction(9, 16) * (electric + magnetic)
                moments[spin_index][4] += electric
                moments[spin_index][5] += magnetic
                electric_derivative = -sigma * Fraction(3, 4)
                magnetic_derivative = sigma * Fraction(3, 4)
                for position, value in enumerate((
                        electric_derivative**3 * electric + magnetic_derivative**3 * magnetic,
                        electric_derivative**4 * electric + magnetic_derivative**4 * magnetic,
                        electric_derivative**2 * electric,
                        electric_derivative**3 * electric,
                        electric_derivative**2 * electric,
                        magnetic_derivative**2 * magnetic,
                        interval(0)), start=7):
                    moments[spin_index][position] += value
            continue
        y = [shifts[k] for k in modes]
        w = sum(y)
        a = Fraction(1, 2) + w
        offset = ((a-1)**2 + sum(v*(2-v) for v in y))/(2*a)
        sinh_f = (offset*(2+offset)).sqrt()
        exp_f = 1 + offset + sinh_f
        spin = (a-1-offset)/sinh_f
        cosine = [1-v/2 for v in y]
        sinh_g = (w*(2+w)).sqrt()
        exp_g = 1 + w + sinh_g
        magnetic = sum(cosine[i]*cosine[j]*2*(y[i]+y[j])
                       for i,j in combinations(range(3), 2))
        electric = (1+w/2)*sum(ci*2*(w-v) for ci,v in zip(cosine,y))
        cross = magnetic*sinh_g/sinh_f
        normalization = multiplicity/(4*a*sinh_g*(1+exp_f**-period)*(1-exp_g**-period))
        for fermion in (1, -1):
            for photon in (1, -1):
                weight = normalization * exp_f**-(lag if fermion == 1 else period-lag)
                weight *= exp_g**-(lag if photon == 1 else period-lag)
                exponential = (exp_f if fermion == 1 else 1/exp_f)
                exponential *= (exp_g if photon == 1 else 1/exp_g)
                derivative = (1/exponential-exponential)/2
                for spin_index, sigma in enumerate((1,-1)):
                    ee = electric*(1-fermion*sigma*spin)
                    bb = magnetic*(1+fermion*sigma*spin)
                    eb = fermion*photon*cross
                    full = ee + bb + 2*eb
                    for position,value in enumerate((full, derivative*full,
                            derivative*(ee+eb), derivative**2*full, ee, bb, eb,
                            derivative**3*full, derivative**4*full,
                            derivative**2*(ee+eb), derivative**3*(ee+eb),
                            derivative**2*ee, derivative**2*bb, derivative**2*eb)):
                        moments[spin_index][position] += weight*value
    assert total_modes == period**3
    return moments


def check_manifest(cache, manifest):
    records=json.loads(manifest.read_text())
    checked=[]
    for entry in records:
        data=(cache/entry['cache_file']).read_bytes()
        assert len(data)==entry['bytes']
        assert hashlib.sha256(data).hexdigest()==entry['sha256']
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==entry['git_blob']
        checked.append({key:entry[key] for key in ('cache_file','git_blob','sha256','bytes')})
    return checked


def signed_bound(period, opposite_cut, source):
    clock = period // 3
    reader_cut = 2 * clock - opposite_cut
    assert 6 <= min(reader_cut, opposite_cut)
    assert max(reader_cut, opposite_cut) <= period - 6
    rows = {lag: full_compact_moments(period, source, lag)
            for lag in sorted({clock, reader_cut, opposite_cut})}
    weights = (-2 * rows[clock][1][1], -2 * rows[clock][0][1])
    assert all(weight.lo > 0 for weight in weights)
    scalar_slope = -rows[clock][0][1] - rows[clock][1][1]
    signed_slope = rows[clock][0][1] - rows[clock][1][1]
    slope_determinant = scalar_slope**2 - signed_slope**2
    original_derivative = sum(weights[i] * rows[clock][i][3] for i in (0, 1))
    assert original_derivative.lo > 0
    derivative_norm = sum(rows[opposite_cut][i][3] for i in (0, 1))
    derivative_signed = rows[opposite_cut][0][3] - rows[opposite_cut][1][3]
    determinant = derivative_norm**2 - derivative_signed**2
    assert determinant.lo > 0
    overlap = [rows[opposite_cut][i][7] + Fraction(3, 4)*sigma*
               (2*rows[opposite_cut][i][9] - rows[opposite_cut][i][3])
               for i, sigma in enumerate((1, -1))]
    ordinary_overlap = sum(overlap)
    signed_overlap = overlap[0] - overlap[1]
    residual_derivative = sum(rows[opposite_cut][i][8] +
            Fraction(3, 2)*sigma*(2*rows[opposite_cut][i][10] - rows[opposite_cut][i][7]) +
            Fraction(9, 16)*(rows[opposite_cut][i][11] + rows[opposite_cut][i][12] -
                             2*rows[opposite_cut][i][13])
            for i, sigma in enumerate((1, -1)))
    propagated_reader = sum(weights[i]**2 * rows[reader_cut][i][0] for i in (0, 1))
    center = -slope_determinant * (derivative_norm*ordinary_overlap -
                                 derivative_signed*signed_overlap)/determinant
    reader_budget = propagated_reader - slope_determinant**2 * derivative_norm/determinant
    residual_budget = residual_derivative - (
        derivative_norm*(ordinary_overlap**2 + signed_overlap**2) -
        2*derivative_signed*ordinary_overlap*signed_overlap)/determinant
    assert reader_budget.lo > 0 and residual_budget.lo > 0
    fluctuation = (reader_budget * residual_budget).sqrt()
    upper = center + fluctuation
    lower = center - fluctuation
    numerator = 2*(rows[clock][0][1]*rows[clock][1][2] -
                   rows[clock][1][1]*rows[clock][0][2])
    signed_pairing = original_derivative + Fraction(3, 2)*numerator
    assert lower.hi < signed_pairing.lo <= signed_pairing.hi < upper.lo
    assert upper.hi < original_derivative.lo
    # Compare with the previous complete positive-weight opposite-cut bound,
    # retaining its full mixed electric/magnetic entries and scalar refit.
    previous_reader = sum(weights[i]*rows[reader_cut][i][3] for i in (0, 1))
    previous_current = sum(weights[i]*rows[opposite_cut][i][0] for i in (0, 1))
    previous_residual = sum(weights[i]*(rows[opposite_cut][i][3] +
        Fraction(3, 2)*sigma*(2*rows[opposite_cut][i][2]-rows[opposite_cut][i][1]) +
        Fraction(9, 16)*(rows[opposite_cut][i][4]+rows[opposite_cut][i][5]-
                         2*rows[opposite_cut][i][6]))
        for i, sigma in enumerate((1, -1)))
    previous_overlap = sum(weights[i]*(sigma*rows[opposite_cut][i][1] +
        Fraction(3, 4)*(rows[opposite_cut][i][4]-rows[opposite_cut][i][5]))
        for i, sigma in enumerate((1, -1)))
    previous_minimum = previous_residual-previous_overlap**2/previous_current
    previous_squared_ratio = previous_reader*previous_minimum/original_derivative**2
    new_upper_ratio = upper/original_derivative
    if period == 96:
        assert new_upper_ratio.hi < Fraction(293, 1000)*source['UNIT']
        assert Fraction(309, 1000)**2*source['UNIT'] < previous_squared_ratio.lo
        assert (new_upper_ratio**2).hi < previous_squared_ratio.lo
    if period == 36:
        assert new_upper_ratio.hi < Fraction(319, 500)*source['UNIT']
        assert (new_upper_ratio**2).lo > previous_squared_ratio.hi
    def enclosure(value): return value.decimal_enclosure()
    return {
        'N': period, 'original_clock': clock,
        'reader_cut': reader_cut, 'residual_cut': opposite_cut,
        'spatial_modes_per_cut': period**3, 'distinct_cuts': len(rows),
        'temporal_orientations': 4, 'complete_moments_per_readout': 14,
        'scope': 'complete compact ordered leading coefficient; not the interacting logarithmic ray',
        'signed_center_over_original_derivative': enclosure(center/original_derivative),
        'fluctuation_over_original_derivative': enclosure(fluctuation/original_derivative),
        'signed_upper_over_original_derivative': enclosure(upper/original_derivative),
        'previous_positive_weight_cauchy_squared_ratio': enclosure(previous_squared_ratio),
        'improves_previous_upper_certificate': period == 96,
        'actual_pairing_over_original_derivative': enclosure(signed_pairing/original_derivative),
        'numerator_upper_over_original_derivative': enclosure(Fraction(2, 3)*(upper/original_derivative-1)),
        'strict_compact_sign_certified': True, 'score_claim': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--manifest', type=Path,
                        default=Path(__file__).with_name('compact_signed_sources.json'))
    parser.add_argument('--period', type=int, nargs='+', default=[36, 96])
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    sources = check_manifest(args.source_cache, args.manifest)
    arithmetic = runpy.run_path(str(args.source_cache/'verify_wide_negative_thermal.py'))
    results = []
    for period in args.period:
        assert period in (36, 96)
        result = signed_bound(period, {36: 13, 96: 36}[period], arithmetic)
        results.append(result)
        print(json.dumps(result), flush=True)
    receipt = {
        'status': 'PASS', 'arithmetic': 'exact outward dyadic rational intervals, 176 bits',
        'sources': sources, 'periods': results,
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    args.output.write_text(json.dumps(receipt, indent=2)+'\n')

