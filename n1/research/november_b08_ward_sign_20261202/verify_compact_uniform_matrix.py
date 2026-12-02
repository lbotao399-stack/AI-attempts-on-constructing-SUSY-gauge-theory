"""Uniform exact interval certificate for the complete compact comparator.

The finite cube is enclosed uniformly over every N >= 96.  The entire
complement is bounded analytically, never removed from the observable.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from pathlib import Path
import importlib.util
import json
import hashlib

source = Path(__file__).with_name('verify_wide_negative_thermal.py')
assert hashlib.sha256(source.read_bytes()).hexdigest() == 'aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25'
spec = importlib.util.spec_from_file_location('thermal_intervals', source)
thermal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(thermal)
Interval, PI, UNIT = thermal.Interval, thermal.PI, thermal.UNIT


def interval_bounds(lo, hi):
    return Interval(Interval(lo).lo, Interval(hi).hi, True)


def intersect(value, lo, hi):
    result = Interval(max(value.lo, Interval(lo).lo), min(value.hi, Interval(hi).hi), True)
    return result


def exponential_negative(value):
    assert value.lo >= 0
    squarings = 0
    reduced = value
    while reduced.hi > UNIT // 8:
        reduced = reduced / 2
        squarings += 1
    term = Interval(1)
    total = term
    for j in range(1, 32):
        term = -term * reduced / j
        total += term
    following = -term * reduced / 32
    total = Interval(total.lo, total.hi + following.hi, True)
    for _ in range(squarings):
        total = total * total
    return intersect(total, 0, 1)


def tail_bound(cube):
    # exp(-1) < 3/8 and q is the maximum centered coordinate.
    assert sum(Fraction(1, factorial(j)) for j in range(6)) > Fraction(8, 3)
    ratio = Fraction(3, 8)
    tail = ratio*(1+4*ratio+ratio*ratio)/(1-ratio)**4
    tail -= sum(Fraction(q**3)*ratio**q for q in range(1, cube+1))
    return 60320 * tail


def enclose(cube=32, minimum=96, maximum=None):
    assert minimum >= 96 and 2*cube < minimum
    assert maximum is None or maximum > minimum
    # sinh(3 sqrt(3)/4)/sqrt(3) < 1, hence N omega >= 3 |n|.
    argument_squared = Fraction(27, 16)
    partial = sum(argument_squared**j / factorial(2*j+1) for j in range(12))
    next_term = argument_squared**12 / factorial(25)
    assert Fraction(3, 4)*(partial + next_term/(1-argument_squared/Fraction(26*27))) < 1
    reciprocal_period = interval_bounds(0 if maximum is None else Fraction(1, maximum), Fraction(1, minimum))
    coordinate = []
    cosine = []
    for n in range(cube+1):
        if n == 0:
            coordinate.append(Interval(0))
            cosine.append(Interval(1))
            continue
        # sin(z)/z decreases on [0,pi/2], proved by its derivative.
        sine = thermal.sine_first_quadrant(PI*n/minimum)
        upper_coordinate = PI*n
        upper_cosine = Interval(1)
        if maximum is not None:
            other_sine = thermal.sine_first_quadrant(PI*n/maximum)
            upper_coordinate = other_sine*maximum
            upper_cosine = 1-other_sine*other_sine
        coordinate.append(Interval((sine*minimum).lo, upper_coordinate.hi, True))
        cosine.append(Interval((1-sine*sine).lo, upper_cosine.hi, True))
    coordinate_square = [x*x for x in coordinate]
    q = reciprocal_period
    q2 = q*q
    rows = [[Interval(0) for _ in range(3)] for _ in range(2)]
    backward_mass = interval_bounds(0, Fraction(1, 2**(minimum//3)))
    vacuum_mass = interval_bounds(1, 1+Fraction(1, 2**minimum))
    # Complete compact harmonic electric and magnetic contributions.
    forward_zero = Interval(6)/vacuum_mass
    backward_zero = 6*backward_mass/vacuum_mass
    electric_zero = [2*forward_zero/3, 2*backward_zero/3]
    magnetic_zero = [backward_zero/3, forward_zero/3]
    for s in range(2):
        rows[s][0] = electric_zero[s] + magnetic_zero[s]
        rows[s][1] = (-1 if s == 0 else 1)*Fraction(3,4)*(electric_zero[s]-magnetic_zero[s])
        rows[s][2] = (-1 if s == 0 else 1)*Fraction(3,4)*electric_zero[s]
    for n in combinations_with_replacement(range(cube+1),3):
        if n == (0,0,0):
            continue
        multiplicity = factorial(3)
        for k in set(n):
            multiplicity //= factorial(n.count(k))
        multiplicity *= 2**sum(k != 0 for k in n)
        squares = [coordinate_square[k] for k in n]
        total = sum(squares, Interval(0))
        cross = sum((squares[i]*squares[j] for i,j in combinations(range(3),2)), Interval(0))
        spatial_mass = Interval(Fraction(1,2)) + 2*q2*total
        cosh_excess = q2*(total+8*q2*cross)/(1+4*q2*total)
        cosh_mass = Fraction(5,4)+cosh_excess
        sinh_mass = (cosh_mass*cosh_mass-1).sqrt()
        spin = intersect((Fraction(-3,4)+2*q2*total-cosh_excess)/sinh_mass,-1,1)
        root = (total*(1+q2*total)).sqrt()
        sinh_photon = 2*q*root
        cosh_photon = 1+2*q2*total
        mass_clock_partial = q*(total+8*q2*cross)/(3*(1+4*q2*total))
        mass_clock = Interval((mass_clock_partial/sinh_mass).lo,
                              (mass_clock_partial/Fraction(3,4)).hi,True)
        photon_clock = 2*total.sqrt()/(3*(1+q2*total).sqrt())
        photon_clock = Interval(photon_clock.lo, (2*total.sqrt()/3).hi, True)
        fermion_weights = [exponential_negative(mass_clock), backward_mass*exponential_negative(2*mass_clock)]
        photon_weights = [exponential_negative(photon_clock), exponential_negative(2*photon_clock)]
        photon_vacuum = 1-exponential_negative(3*photon_clock)
        scalar = multiplicity/(8*spatial_mass*root*vacuum_mass*photon_vacuum)
        cosines = [cosine[k] for k in n]
        electric = 4*(1+q2*total)*sum((cosines[i]*sum((squares[j] for j in range(3) if j!=i),Interval(0)) for i in range(3)),Interval(0))
        magnetic = 4*sum((cosines[i]*cosines[j]*(squares[i]+squares[j]) for i,j in combinations(range(3),2)),Interval(0))
        mixed = magnetic*sinh_photon/sinh_mass
        for fi,f in enumerate((1,-1)):
            for gi,g in enumerate((1,-1)):
                weight = scalar*fermion_weights[fi]*photon_weights[gi]
                derivative = -f*sinh_mass*cosh_photon-g*cosh_mass*sinh_photon
                for si,s in enumerate((1,-1)):
                    ee = electric*(1-f*s*spin)
                    bb = magnetic*(1+f*s*spin)
                    em = f*g*mixed
                    full = ee+bb+2*em
                    full = Interval(max(0,full.lo),full.hi,True)
                    rows[si][0] += weight*full
                    rows[si][1] += weight*derivative*full
                    rows[si][2] += weight*derivative*(ee+em)
    tail = tail_bound(cube)
    for row in rows:
        row[0] += interval_bounds(0,tail)
        row[1] += interval_bounds(-63*tail,63*tail)
        row[2] += interval_bounds(-63*tail,63*tail)
    assert all(r[0].lower() > 0 for r in rows)
    matrix = [[r[1]/r[0],r[2]/r[0]] for r in rows]
    determinant = matrix[0][0]*matrix[1][1]-matrix[1][0]*matrix[0][1]
    squared = sum(v*v for row in matrix for v in row)
    assert determinant.upper() < Fraction(-7,16)
    assert squared.upper() < Fraction(49,16)
    return {'minimum_period':minimum,'maximum_period':maximum,'cube':cube,'tail':str(tail),
            'normalized_matrix_smallest_singular_value_gt':'1/4',
            'rows':[[v.decimal_enclosure() for v in row] for row in rows],
            'matrix':[[v.decimal_enclosure() for v in row] for row in matrix],
            'determinant':determinant.decimal_enclosure(),
            'frobenius_squared':squared.decimal_enclosure()}


if __name__ == '__main__':
    for lower, upper in ((96,128),(128,192),(192,384),(384,None)):
        print(json.dumps(enclose(32,lower,upper)),flush=True)
