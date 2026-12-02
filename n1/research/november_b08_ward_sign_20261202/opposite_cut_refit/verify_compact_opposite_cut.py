"""Exact full compact-source test of opposite-cut refitting.

This is an ordered weak-coupling reference calculation, not the interacting
signed integral at beta=4 log N. All spatial modes, all temporal orientations,
complete compact zero modes and original spinor readers remain.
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


def weighted_readings(rows, weights):
    current=sum(weights[i]*rows[i][0] for i in (0,1))
    derivative=sum(weights[i]*rows[i][3] for i in (0,1))
    cross_slope=sum(weights[i]*sigma*rows[i][1] for i,sigma in enumerate((1,-1)))
    electric=sum(weights[i]*rows[i][4] for i in (0,1))
    magnetic=sum(weights[i]*rows[i][5] for i in (0,1))
    mixed=sum(weights[i]*rows[i][6] for i in (0,1))
    residual=sum(weights[i]*(rows[i][3]+Fraction(3,2)*sigma*(2*rows[i][2]-rows[i][1])+Fraction(9,16)*(rows[i][4]+rows[i][5]-2*rows[i][6])) for i,sigma in enumerate((1,-1)))
    overlap=cross_slope+Fraction(3,4)*(electric-magnetic)
    assert current.lo>0
    refitted=residual-overlap**2/current
    assert refitted.lo>0
    return {'current':current,'derivative':derivative,'cross_slope':cross_slope,
            'electric':electric,'magnetic':magnetic,'mixed':mixed,
            'residual':residual,'overlap':overlap,'refitted':refitted,
            'coefficient':overlap/current}


def verify(period, opposite_cut, source):
    clock=period//3
    reader_cut=2*clock-opposite_cut
    assert 4 <= min(reader_cut,opposite_cut) <= max(reader_cut,opposite_cut) <= period-4
    rows={lag:full_compact_moments(period,source,lag) for lag in sorted({clock,reader_cut,opposite_cut})}
    weights=(-2*rows[clock][1][1],-2*rows[clock][0][1])
    assert all(weight.lo>0 for weight in weights)
    base=weighted_readings(rows[clock],weights)
    shifted=weighted_readings(rows[opposite_cut],weights)
    reader=weighted_readings(rows[reader_cut],weights)
    assert base['cross_slope'].lo<=0<=base['cross_slope'].hi
    assert shifted['cross_slope'].hi<0
    original_ratio=base['refitted']/base['derivative']
    opposite_ratio=reader['derivative']*shifted['refitted']/base['derivative']**2
    frozen_square=shifted['residual']-2*base['coefficient']*shifted['overlap']+base['coefficient']**2*shifted['current']
    gain=shifted['current']*(shifted['coefficient']-base['coefficient'])**2
    gain_difference=frozen_square-shifted['refitted']
    assert gain.lo>0 and gain_difference.lo>0
    assert gain.lo<=gain_difference.hi and gain_difference.lo<=gain.hi
    assert opposite_ratio.hi<original_ratio.lo<original_ratio.hi<source['UNIT']
    # Ward pairing is evaluated only at the original clock.  The ratio
    # estimates the opposite-cut Cauchy product over its derivative square.
    numerator=2*(rows[clock][0][1]*rows[clock][1][2]-rows[clock][1][1]*rows[clock][0][2])
    pairing=base['derivative']+Fraction(3,2)*numerator
    assert (pairing**2).hi < (reader['derivative']*shifted['refitted']).lo
    assert numerator.hi<0
    def enclosure(v):return v.decimal_enclosure()
    return {'N':period,'original_clock':clock,'reader_cut':reader_cut,'residual_cut':opposite_cut,
            'scope':'complete compact ordered leading coefficient; not the interacting logarithmic ray',
            'spatial_modes_per_cut':period**3,'distinct_cuts':len(rows),'temporal_orientations':4,
            'original_ratio':enclosure(original_ratio),'opposite_refitted_ratio':enclosure(opposite_ratio),
            'original_coefficient':enclosure(base['coefficient']),
            'opposite_coefficient':enclosure(shifted['coefficient']),
            'mandatory_cross_slope_over_current':enclosure(shifted['cross_slope']/shifted['current']),
            'refitting_gain_over_opposite_current':enclosure(gain/shifted['current']),
            'fixed_pairing_over_original_derivative':enclosure(pairing/base['derivative']),
            'strict_gain_certified':True,'score_claim':False}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--source-cache',type=Path,required=True)
    parser.add_argument('--manifest',type=Path,default=Path(__file__).with_name('compact_opposite_sources.json'))
    parser.add_argument('--period',type=int,nargs='+',default=[36,96])
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    checked=check_manifest(args.source_cache,args.manifest)
    source=runpy.run_path(str(args.source_cache/'verify_wide_negative_thermal.py'))
    results=[]
    for period in args.period:
        assert period in (36,96)
        result=verify(period,{36:13,96:36}[period],source)
        results.append(result)
        print(json.dumps(result),flush=True)
    receipt={'status':'PASS','arithmetic':'exact outward dyadic rational intervals, 176 bits',
             'sources':checked,'periods':results,
             'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')


