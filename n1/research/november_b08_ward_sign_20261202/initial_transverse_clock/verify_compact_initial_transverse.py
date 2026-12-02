"""Complete original-clock compact-leading transverse residual diagnostic.

Every momentum, all four temporal orientations, both original spin readers,
the compact spatial-zero covariance, and independent integrated rows remain.
This checks the compact ordered leading coefficient, not the interacting
integral at beta=4 log N. Only exact outward rational interval arithmetic is used.
"""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import combinations, combinations_with_replacement
import json
from math import factorial, prod
from pathlib import Path
import runpy


def load_arithmetic(source_cache):
    path = source_cache / 'verify_wide_negative_thermal.py'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        'aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25')
    return runpy.run_path(str(path))


def full_compact_moments(period, source):
    assert period >= 36 and period % 3 == 0
    interval = source['Interval']
    pi = source['PI']
    sine = source['sine_first_quadrant']
    lag = period // 3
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
    moments = [[interval(0) for _ in range(7)] for _ in range(2)]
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
                            derivative*(ee+eb), derivative**2*full, ee, bb, eb)):
                        moments[spin_index][position] += weight*value
    assert total_modes == period**3
    return moments


def verify(period, source):
    rows = full_compact_moments(period, source)
    current = rows[0][0] + rows[1][0]
    gamma_current = rows[0][0] - rows[1][0]
    slope = -(rows[0][1] + rows[1][1])
    gamma_slope = rows[0][1] - rows[1][1]
    weights = (slope + gamma_slope, slope - gamma_slope)
    assert all(v.lo > 0 for v in weights)
    current_weighted = sum(weights[i]*rows[i][0] for i in (0,1))
    derivative_weighted = sum(weights[i]*rows[i][3] for i in (0,1))
    electric_weighted = sum(weights[i]*rows[i][4] for i in (0,1))
    magnetic_weighted = sum(weights[i]*rows[i][5] for i in (0,1))
    cross_weighted = sum(weights[i]*rows[i][6] for i in (0,1))
    numerator = 2*(rows[0][1]*rows[1][2]-rows[1][1]*rows[0][2])
    full_residual = derivative_weighted + 3*numerator
    full_residual += Fraction(9,16)*(electric_weighted+magnetic_weighted-2*cross_weighted)
    transverse = full_residual - Fraction(9,16)*(electric_weighted-magnetic_weighted)**2/current_weighted
    gram = electric_weighted*magnetic_weighted-cross_weighted**2
    alternate = derivative_weighted + 3*numerator + Fraction(9,4)*gram/current_weighted
    assert transverse.lo <= alternate.hi and alternate.lo <= transverse.hi
    derivative_floor = (slope**2-gamma_slope**2)*current_weighted/(current**2-gamma_current**2)
    assert derivative_weighted.hi >= derivative_floor.lo
    assert numerator.hi < 0
    assert transverse.lo > 0
    assert transverse.hi < derivative_weighted.lo
    assert transverse.hi < derivative_floor.lo
    assert full_residual.hi * 9 < derivative_floor.lo * 4
    return {'N':period,'mass':'-1/2','clock':period//3,
        'scope':'complete compact ordered leading coefficient; not interacting logarithmic ray',
        'spatial_modes':period**3,'temporal_orientations_per_nonzero_mode':4,
        'transverse_over_derivative_squared':(transverse/derivative_weighted).decimal_enclosure(),
        'transverse_over_derivative_floor':(transverse/derivative_floor).decimal_enclosure(),
        'full_residual_over_derivative_squared':(full_residual/derivative_weighted).decimal_enclosure(),
        'full_residual_over_derivative_floor':(full_residual/derivative_floor).decimal_enclosure(),
        'transverse_over_current_weighted':(transverse/current_weighted).decimal_enclosure(),
        'derivative_floor_over_current_weighted':(derivative_floor/current_weighted).decimal_enclosure()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache',type=Path,required=True)
    parser.add_argument('--period',type=int,nargs='+',default=[36])
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    source = load_arithmetic(args.source_cache)
    results = []
    for period in args.period:
        result = verify(period, source)
        results.append(result)
        print(json.dumps(result),flush=True)
    if args.output:
        args.output.write_text(json.dumps({'periods':results},indent=2)+'\n')
