"""Exact original-clock complete compact residual bound on all N >= 96.

The finite cube and its complete analytic complement are both retained.
This is a compact ordered leading coefficient, not the finite-beta gauge law.
"""

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, combinations_with_replacement
import json
from math import factorial
from pathlib import Path
import runpy


def load_source(cache):
    path = cache / 'verify_compact_uniform_matrix.py'
    data = path.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == (
        '4045726cd8a729eae039462b69eece149e5298c9')
    return runpy.run_path(str(path))


def enclose(source, minimum, maximum, cube=32):
    assert minimum >= 96 and 2*cube < minimum
    assert maximum is None or maximum > minimum
    Interval = source['Interval']
    PI = source['PI']
    bounds = source['interval_bounds']
    intersect = source['intersect']
    exp_negative = source['exponential_negative']
    sine_function = source['thermal'].sine_first_quadrant
    # Same exact proof of N omega >= 3 |n| as the immutable source.
    value = Fraction(27,16)
    partial = sum(value**j/factorial(2*j+1) for j in range(12))
    remainder = value**12/factorial(25)/(1-value/Fraction(26*27))
    assert Fraction(3,4)*(partial+remainder) < 1
    reciprocal = bounds(0 if maximum is None else Fraction(1,maximum),Fraction(1,minimum))
    coordinates = []
    cosines = []
    for coordinate in range(cube+1):
        if coordinate == 0:
            coordinates.append(Interval(0))
            cosines.append(Interval(1))
            continue
        sine = sine_function(PI*coordinate/minimum)
        top_coordinate = PI*coordinate
        top_cosine = Interval(1)
        if maximum is not None:
            other = sine_function(PI*coordinate/maximum)
            top_coordinate = other*maximum
            top_cosine = 1-other*other
        coordinates.append(Interval((sine*minimum).lo,top_coordinate.hi,True))
        cosines.append(Interval((1-sine*sine).lo,top_cosine.hi,True))
    squares = [x*x for x in coordinates]
    reciprocal_square = reciprocal*reciprocal
    # Each row is full norm, centered derivative, full heavy residual norm.
    rows = [[Interval(0) for _ in range(3)] for _ in range(2)]
    backward = bounds(0,Fraction(1,2**(minimum//3)))
    vacuum = bounds(1,1+Fraction(1,2**minimum))
    forward_zero, backward_zero = 6/vacuum, 6*backward/vacuum
    electric_zero = [2*forward_zero/3,2*backward_zero/3]
    magnetic_zero = [backward_zero/3,forward_zero/3]
    for spin_index, sigma in enumerate((1,-1)):
        rows[spin_index][0] = electric_zero[spin_index]+magnetic_zero[spin_index]
        rows[spin_index][1] = -sigma*Fraction(3,4)*(electric_zero[spin_index]-magnetic_zero[spin_index])
        # Each entire compact zero contribution has exactly zero heavy residual.
    included_modes = 0
    for modes in combinations_with_replacement(range(cube+1),3):
        if modes == (0,0,0):
            continue
        multiplicity = factorial(3)
        for coordinate in set(modes):
            multiplicity //= factorial(modes.count(coordinate))
        multiplicity *= 2**sum(coordinate != 0 for coordinate in modes)
        included_modes += multiplicity
        coordinate_squares = [squares[k] for k in modes]
        total = sum(coordinate_squares,Interval(0))
        cross = sum((coordinate_squares[i]*coordinate_squares[j]
                     for i,j in combinations(range(3),2)),Interval(0))
        spatial_mass = Fraction(1,2)+2*reciprocal_square*total
        excess = reciprocal_square*(total+8*reciprocal_square*cross)/(1+4*reciprocal_square*total)
        cosh_mass = Fraction(5,4)+excess
        sinh_mass = (cosh_mass*cosh_mass-1).sqrt()
        spin = intersect((Fraction(-3,4)+2*reciprocal_square*total-excess)/sinh_mass,-1,1)
        root = (total*(1+reciprocal_square*total)).sqrt()
        sinh_photon = 2*reciprocal*root
        cosh_photon = 1+2*reciprocal_square*total
        mass_partial = reciprocal*(total+8*reciprocal_square*cross)/(3*(1+4*reciprocal_square*total))
        mass_clock = Interval((mass_partial/sinh_mass).lo,(mass_partial/Fraction(3,4)).hi,True)
        photon_clock = 2*total.sqrt()/(3*(1+reciprocal_square*total).sqrt())
        photon_clock = Interval(photon_clock.lo,(2*total.sqrt()/3).hi,True)
        fermions = [exp_negative(mass_clock),backward*exp_negative(2*mass_clock)]
        photons = [exp_negative(photon_clock),exp_negative(2*photon_clock)]
        photon_vacuum = 1-exp_negative(3*photon_clock)
        scalar = multiplicity/(8*spatial_mass*root*vacuum*photon_vacuum)
        cosine = [cosines[k] for k in modes]
        electric = 4*(1+reciprocal_square*total)*sum((cosine[i]*sum((coordinate_squares[j]
                    for j in range(3) if j != i),Interval(0)) for i in range(3)),Interval(0))
        magnetic = 4*sum((cosine[i]*cosine[j]*(coordinate_squares[i]+coordinate_squares[j])
                         for i,j in combinations(range(3),2)),Interval(0))
        mixed = magnetic*sinh_photon/sinh_mass
        for fermion_index, fermion in enumerate((1,-1)):
            for photon_index, photon in enumerate((1,-1)):
                weight = scalar*fermions[fermion_index]*photons[photon_index]
                derivative = -fermion*sinh_mass*cosh_photon-photon*cosh_mass*sinh_photon
                for spin_index, sigma in enumerate((1,-1)):
                    ee = electric*(1-fermion*sigma*spin)
                    bb = magnetic*(1+fermion*sigma*spin)
                    eb = fermion*photon*mixed
                    full = ee+bb+2*eb
                    full = Interval(max(0,full.lo),full.hi,True)
                    residual = (derivative+sigma*Fraction(3,4))**2*ee
                    residual += (derivative-sigma*Fraction(3,4))**2*bb
                    residual += 2*(derivative**2-Fraction(9,16))*eb
                    # Positivity is the complete 2x2 E/B Gram, not term deletion.
                    residual = Interval(max(0,residual.lo),residual.hi,True)
                    rows[spin_index][0] += weight*full
                    rows[spin_index][1] += weight*derivative*full
                    rows[spin_index][2] += weight*residual
    assert included_modes == (2*cube+1)**3-1
    tail = source['tail_bound'](cube)
    for row in rows:
        row[0] += bounds(0,tail)
        row[1] += bounds(-63*tail,63*tail)
        row[2] += bounds(0,Fraction(255,4)**2*tail)
    assert all(row[0].lo > 0 and row[1].hi < 0 for row in rows)
    weight_plus, weight_minus = -2*rows[1][1],-2*rows[0][1]
    current_weighted = weight_plus*rows[0][0]+weight_minus*rows[1][0]
    residual_weighted = weight_plus*rows[0][2]+weight_minus*rows[1][2]
    derivative_floor = rows[0][1]*rows[1][1]*current_weighted/(rows[0][0]*rows[1][0])
    ratio = residual_weighted/derivative_floor
    assert ratio.hi < Interval(Fraction(4,9)).lo
    return {'minimum_period':minimum,'maximum_period':maximum,'cube':cube,
        'scope':'complete compact ordered leading coefficient; not interacting logarithmic ray',
        'explicit_nonzero_modes':included_modes,'current_tail':str(tail),
        'full_heavy_residual_tail':str(Fraction(255,4)**2*tail),
        'full_residual_over_derivative_floor':ratio.decimal_enclosure(),
        'bound':'strictly less than 4/9',
        'rows':[[x.decimal_enclosure() for x in row] for row in rows]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache',type=Path,required=True)
    parser.add_argument('--minimum',type=int)
    parser.add_argument('--maximum',type=int)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    source = load_source(args.source_cache)
    ranges = [(args.minimum,args.maximum)] if args.minimum else [(96,128),(128,192),(192,384),(384,None)]
    results = []
    for minimum,maximum in ranges:
        result = enclose(source,minimum,maximum)
        results.append(result)
        print(json.dumps(result),flush=True)
    if args.output:
        args.output.write_text(json.dumps({'uniform_intervals':results},indent=2)+'\n')
