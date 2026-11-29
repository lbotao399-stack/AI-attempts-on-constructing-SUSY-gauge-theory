#!/usr/bin/env python3
"""Independent regular-point inverse-Gaussian and Haar checks of local tensor.

This inverse is used only at a nonsingular auxiliary fixture point. The
published physical algorithm continues to use the full Pfaffian polynomial.
"""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import factorial
from pathlib import Path
import sys
import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'tensor'))
import structured_haar as author

COUNTS = defaultdict(int)


def require(group, value):
    COUNTS[group] += 1
    assert bool(value), (group, COUNTS[group])


def independent_pfaffians(matrix, derivative):
    @lru_cache(None)
    def both(indices):
        if not indices:
            return sp.S.One, sp.S.Zero
        first, remaining = indices[0], indices[1:]
        value = derivative_value = sp.S.Zero
        for position, partner in enumerate(remaining):
            rest = remaining[:position] + remaining[position+1:]
            sub, derivative_sub = both(rest)
            sign = (-1)**position
            value += sign * matrix[first,partner] * sub
            derivative_value += sign * (derivative[first,partner] * sub
                                        + matrix[first,partner] * derivative_sub)
        return sp.expand(value), sp.expand(derivative_value)
    return both


def evaluate(polynomial, point):
    return sp.expand(sum(author.QQ_I.to_sympy(value) * sp.prod(
        point[a]**powers[a] for a in range(4)) for powers,value in polynomial.items()))


@lru_cache(None)
def independent_moment(powers):
    if any(a%2 for a in powers):
        return sp.S.Zero
    # Gaussian Wick counts divided by the radial moment of a four-real-
    # coordinate Gaussian. This is independent of the author's factorial code.
    numerator = 1
    for a in powers:
        for factor in range(1,a,2):
            numerator *= factor
    denominator = 1
    for k in range(sum(powers)//2):
        denominator *= 4+2*k
    return sp.Rational(numerator,denominator)


def independent_pair(first, second):
    value = sp.S.Zero
    for a, av in first.items():
        av = author.QQ_I.to_sympy(av)
        for b, bv in second.items():
            powers = tuple(x+y for x,y in zip(a,b))
            value += av * sp.conjugate(author.QQ_I.to_sympy(bv)) * independent_moment(powers)
    return sp.expand(value)


def main():
    data = author.fixture_data()
    point = (sp.Rational(1,2),)*4
    matrix = data['skew'].subs(dict(zip(author.QUATERNION, point)))
    charge = data['charge']
    require('complete_inverse_gaussian', matrix.T == -matrix)
    require('complete_inverse_gaussian', matrix.det() != 0)
    direct_pf = independent_pfaffians(matrix, charge)
    vacuum, vacuum_mass = direct_pf(tuple(range(12)))
    charge_pf = independent_pfaffians(charge, sp.zeros(12))(tuple(range(12)))[0]
    require('complete_inverse_gaussian', charge_pf == -1)
    inverse = matrix.inv()
    inverse_mass = -inverse * charge * inverse
    inverse_pf = independent_pfaffians(inverse, inverse_mass)
    require('complete_inverse_gaussian', sp.expand(vacuum_mass-vacuum*sp.trace(inverse*charge)/2) == 0)
    source_polynomials = author.complete_source_polynomial()
    mass_polynomials = author.complete_source_polynomial(True)
    for indices in source_polynomials:
        gaussian, gaussian_mass = inverse_pf(indices)
        value = vacuum * gaussian / charge_pf
        mass_value = (vacuum_mass*gaussian+vacuum*gaussian_mass)/charge_pf
        require('complete_inverse_gaussian', sp.expand(value-evaluate(source_polynomials[indices], point)) == 0)
        require('complete_inverse_gaussian', sp.expand(mass_value-evaluate(mass_polynomials[indices], point)) == 0)

    polynomials = author.fixture_polynomials()
    computed = {}
    for first,second in author.THIRTEEN_PAIRS:
        value = independent_pair(polynomials[first],polynomials[second])
        require('signed_thirteen_Haar_contractions', value == author.haar_pair(polynomials[first],polynomials[second]))
        computed[first+' '+second] = str(value)
    require('signed_thirteen_Haar_contractions', computed['fixture_s2 fixture_s1'] == '-9189437/105')
    require('signed_thirteen_Haar_contractions', computed['fixture_s2 fixture_c1'] == '-42387986/21')
    require('signed_thirteen_Haar_contractions', computed['fixture_s1 fixture_c1'] == '224205298/35')
    require('signed_thirteen_Haar_contractions', sp.Rational(2995163663,420)-sp.Rational(3031921411,420) == -sp.Rational(9189437,105))

    # The general degree counts concern combined complete polynomials, not
    # the number of gauge nodes or a full-lattice running time.
    count_source = sum(1 for e0 in (0,1) for e1 in range(14)
                       for e2 in range(14) for e3 in range(14)
                       if e0+e1+e2+e3<=13)
    count_direct = sum(1 for e0 in (0,2) for k1 in range(14)
                       for k2 in range(14) for k3 in range(14)
                       if e0+2*(k1+k2+k3)<=26)
    count_combined = sum(1 for k1 in range(14) for k2 in range(14)
                        for k3 in range(14) if k1+k2+k3<=13)
    require('complete_degree_counts', count_source == 1015)
    require('complete_degree_counts', count_direct == 1015)
    require('complete_degree_counts', count_combined == 560)
    require('complete_degree_counts', len(source_polynomials) == 2048)

    files = ['tensor/structured_haar_bilinears.md','tensor/structured_haar.py',
             'tensor/verify_structured_haar.py']
    result = {'reviewer':'ChatGPT, GPT-6 Astra Pro, /root',
              'groups':dict(COUNTS),'group_count':len(COUNTS),
              'internal_assertions':sum(COUNTS.values()),
              'input_commit':'0325a3c896573496f97788d120467392999c42d0',
              'independent_regular_point_vacuum_Pfaffian':str(vacuum),
              'independent_regular_point_vacuum_mass_derivative':str(vacuum_mass),
              'full_even_source_coefficients_checked':2048,
              'full_mass_source_coefficients_checked':2048,
              'thirteen_signed_Haar_values':computed,
              'physical_endpoints_evaluated':0,
              'physical_inverse_used':False,
              'reviewed_hashes':{name:sha256((HERE.parent/name).read_bytes()).hexdigest() for name in files},
              'review_verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
