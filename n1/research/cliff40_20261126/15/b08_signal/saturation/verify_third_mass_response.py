#!/usr/bin/env python3
"""Exact checks for the complete third Gaussian mass-response theorem.

Finite Fourier fixtures include every fine thermal momentum and every original
forest weight.  Their local twelve-coordinate moments are exact marginals of
the complete Gaussian, not a restricted integration over selected fields.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import argparse
import hashlib
import json
import math
import sympy as sp

ROOT = Path(__file__).resolve().parent
COUNT = Counter()


def check(condition, family):
    if not condition:
        raise AssertionError(family)
    COUNT[family] += 1


def same(left, right, family):
    check(left == right or sp.cancel(left-right) == 0, family)


class Q3:
    """Exact a+b sqrt(3), used for complete period-three and period-six grids."""
    __slots__ = ('a', 'b')

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Q3) else Q3(value)

    def __add__(self, other):
        other = self.coerce(other)
        return Q3(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        other = self.coerce(other)
        return Q3(self.a*other.a+3*self.b*other.b,
                  self.a*other.b+self.b*other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        denominator = other.a*other.a-3*other.b*other.b
        if denominator == 0:
            raise ZeroDivisionError
        return self*Q3(other.a/denominator, -other.b/denominator)

    def __rtruediv__(self, other):
        return self.coerce(other)/self

    def __pow__(self, n):
        if n < 0:
            return (1/self)**(-n)
        result, base = Q3(1), self
        while n:
            if n & 1:
                result = result*base
            base = base*base
            n >>= 1
        return result

    def __eq__(self, other):
        other = self.coerce(other)
        return self.a == other.a and self.b == other.b

    def text(self):
        return str(self.a) if not self.b else f'{self.a}+({self.b})*sqrt(3)'


PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
GAMMA = [sp.diag(1, 1, -1, -1)]
for sigma in PAULI:
    GAMMA.append(sp.zeros(2).row_join(sp.I*sigma)
                 .col_join((-sp.I*sigma).row_join(sp.zeros(2))))
J2 = sp.Matrix([[0, 1], [-1, 0]])
C4 = sp.zeros(2).row_join(J2).col_join(J2.row_join(sp.zeros(2)))
C12 = sp.diag(C4, C4, C4)


def clifford_and_prices():
    for mu, nu in product(range(4), repeat=2):
        check(GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu]
              == 2*int(mu == nu)*sp.eye(4), 'full_clifford_relations')
    check(C12.T == -C12 and C12.H*C12 == sp.eye(12),
          'full_twelve_coordinate_charge')
    check(sum(abs(C4[i,j]) for i,j in product(range(4), repeat=2)) <= 8,
          'unitary_charge_entry_bound')
    check(F(4,2)*3*8 == 48, 'complete_mass_insertion_price')
    check(sum(4*abs(C12[i,j]) for i,j in combinations(range(12),2)) <= 48,
          'actual_full_mass_insertion_norm')

    w = sp.Symbol('w', real=True)
    s = sp.symbols('s0:4', real=True)
    slash = sum((GAMMA[mu]*s[mu] for mu in range(4)), sp.zeros(4))
    s2 = sum(x*x for x in s)
    numerator = w*sp.eye(4)-sp.I*slash
    same(sp.trace(numerator**4), 4*(w**4-6*w*w*s2+s2*s2),
         'full_spinor_fourth_inverse_trace')
    same(w**4-6*w*w*s2+s2*s2, (w*w+s2)**2-8*w*w*s2,
         'positive_term_and_uniform_negative_term')
    u, v = sp.symbols('u v', nonnegative=True)
    same(8/(u+v)-32*u*v/(u+v)**4,
         8*((u+v)**3-4*u*v)/(u+v)**4,
         'negative_term_algebra')
    # The proof uses w <= (w^2+s^2)/2 and s^2 <= w^2+s^2.
    for w0, s20 in product([F(0),F(1,8),F(1,2),F(1),F(2),F(4)],
                          [F(0),F(1,8),F(1,2),F(1),F(2),F(4)]):
        denominator = w0*w0+s20
        if denominator > 0 and denominator >= 2*w0:
            trace = 4/denominator**2-32*w0*w0*s20/denominator**4
            check(trace >= 4/denominator**2-8/denominator,
                  'global_trace_lower_inequality')

    check(F(2)*3**4*F(21,64) == F(1701,32), 'third_covariance_gram_price')
    check(3/(F(4,9)*F(2,15)) == F(405,8), 'mixed_covariance_chain_price')
    check(math.factorial(3)*F(9,8)**3 == F(2187,256), 'triple_covariance_chain_price')
    check(F(405,8)+F(2187,256) == F(15147,256), 'complete_third_chain_constant')
    check(F(3,8)*F(1701,32) == F(5103,256), 'complete_harmonic_coefficient')
    check(5103*2592**2 < 5120*2591**2, 'integer_harmonic_rounding')
    check(15147 < 15360, 'integer_constant_rounding')
    check(F(64,65)**2 >= F(8,9), 'low_momentum_inverse_price')
    check(81*(1-F(2,3)*F(1,16)) == F(621,8) > 72,
          'complete_forest_low_momentum_price')
    check(72*F(8,9) == 64, 'complete_low_momentum_product')
    check(F(16*64,2**12) == F(1,4), 'dyadic_box_integral_price')
    check(F(12,4)/48 == F(1,16), 'mass_norm_logarithmic_price')
    check(F(24)*F(135,16)/48 == F(135,32), 'uniform_negative_constant')


def shells_and_boxes():
    for k in range(1, 9):
        half, integer = F(2*k-1,2), F(k)
        time = [F(2*j+1,2) for j in range(-k,k)]
        space = list(range(-k,k+1))
        half_count = int_count = 0
        for point in product(time,space,space,space):
            maximum = max(abs(x) for x in point)
            half_count += maximum == half
            int_count += maximum == integer
        check(half_count == 2*(2*k-1)**3, 'complete_half_integer_shell_count')
        check(int_count == 48*k**3+4*k, 'complete_integer_shell_count')
        exact = F(half_count,1)/half**4+F(int_count,k**4)
        check(exact == F(32,2*k-1)+F(48,k)+F(4,k**3), 'complete_fourth_power_shell_formula')
        check(exact <= F(84,k), 'complete_fourth_power_shell_price')
    for period in range(1,31):
        ceiling = (period+1)//2
        check(F(1,256)*sum(F(84,k) for k in range(1,ceiling+1))
              == F(21,64)*sum(F(1,k) for k in range(1,ceiling+1)),
              'thermal_normalized_shell_prefactor')

    seen = set()
    for k in range(3):
        points = set()
        for j in product(range(2**k,2**(k+1)),repeat=4):
            for signs in product([-1,1],repeat=4):
                point = (signs[0]*(F(j[0])+F(1,2)),)+tuple(signs[i]*j[i] for i in range(1,4))
                points.add(point)
                check(sum(x*x for x in point) < 2**(2*k+4),
                      'all_signed_dyadic_coordinate_bounds')
                check(point[0].denominator == 2 and all(F(x).denominator == 1 for x in point[1:]),
                      'all_signed_thermal_coordinates')
        check(len(points) == 16*2**(4*k), 'complete_signed_dyadic_cardinality')
        check(not seen.intersection(points), 'dyadic_levels_disjoint')
        seen.update(points)
        for fine_period in [129*2**k, 3*(128*2**k//3+1), 192*2**k]:
            check(fine_period % 3 == 0 and fine_period >=128*2**k,
                  'dyadic_fine_period_intake')
            check(F(2**(2*k+10),fine_period**2) <= F(1,16),
                  'dyadic_small_momentum_domain')
    for k in range(30):
        check(F(16*2**(4*k)*64,2**(4*k+12)) == F(1,4),
              'all_dyadic_scale_prefactors')


def pfaffian(matrix):
    n = matrix.rows
    if n == 0:
        return sp.Integer(1)
    if n & 1:
        return sp.Integer(0)
    result = sp.Integer(0)
    for j in range(1,n):
        if matrix[0,j]:
            keep = [i for i in range(1,n) if i != j]
            result += (-1)**(j+1)*matrix[0,j]*pfaffian(matrix.extract(keep,keep))
    return result


def complete_fourier_fixture(period):
    half, root_half = Q3(F(1,2)), Q3(0,F(1,2))
    if period == 3:
        temporal=[(half,root_half),(Q3(-1),Q3()),(half,-root_half)]
        spatial=[(Q3(1),Q3()),(-half,root_half),(-half,-root_half)]
    elif period == 6:
        temporal=[(root_half,half),(Q3(),Q3(1)),(-root_half,half),
                  (-root_half,-half),(Q3(),Q3(-1)),(root_half,-half)]
        spatial=[(Q3(1),Q3()),(half,root_half),(-half,root_half),
                 (Q3(-1),Q3()),(-half,-root_half),(half,-root_half)]
    else:
        raise ValueError(period)
    weight_total = Q3()
    scalars = [Q3() for _ in range(4)]
    vectors = [[Q3() for _ in range(4)] for _ in range(4)]
    mode_count = 0
    for momentum in product(temporal,spatial,spatial,spatial):
        mode_count += 1
        w = sum((1-c for c,s in momentum),Q3())
        s2 = sum((s*s for c,s in momentum),Q3())
        denominator = w*w+s2
        check(denominator != 0,'all_full_thermal_modes_invertible')
        weight = Q3(F(1,81))
        for c,s in momentum:
            check(c*c+s*s == 1,'all_fourier_coordinate_identities')
            weight = weight*(1+2*c)**2
        weight_total += weight
        scalar_numerators=[w,w*w-s2,w**3-3*w*s2,w**4-6*w*w*s2+s2*s2]
        vector_numerators=[Q3(1),2*w,3*w*w-s2,4*w**3-4*w*s2]
        for order in range(4):
            scalars[order] += weight*scalar_numerators[order]/denominator**(order+1)
            for mu in range(4):
                vectors[order][mu] += weight*momentum[mu][1]*vector_numerators[order]/denominator**(order+1)
    check(mode_count == period**4,'all_fine_fourier_modes_retained')
    check(weight_total == period**4,'complete_forest_weight_identity')
    for vector in vectors:
        for value in vector:
            check(value == 0,'complete_local_spinor_vector_cancellation')
    for value in scalars:
        check(value.b == 0,'complete_scalar_fourier_sum_is_rational')
    averages=[x.a/period**4 for x in scalars]
    jets=[F(1,3)*(1+averages[0]),-F(1,3)*averages[1],
          F(2,3)*averages[2],-2*averages[3]]
    check(-6*jets[3] == 12*averages[3], 'full_mass_density_third_response_identity')
    if period == 3:
        m=sp.Symbol('m')
        exact=sp.Rational(1,3)*(1+sp.Rational(8,9)*(m+sp.Rational(1,2))/(m*m+m+1)
                               +sp.Rational(1,9)/(m+2))
        for order in range(4):
            same(sp.diff(exact,m,order).subs(m,0),sp.Rational(jets[order].numerator,jets[order].denominator),
                 'independent_complete_forest_mass_function')
        check(-6*jets[3] == F(-21,4),'complete_period_three_mass_insertion')

    m=sp.Symbol('z')
    series=sum(sp.Rational(value.numerator,value.denominator)*m**j/sp.factorial(j)
               for j,value in enumerate(jets))
    powers={k:sp.expand(series**k).coeff(m,3)*6 for k in range(7)}
    c_inverse=C12.inv()
    nonzero=0
    for mask in range(1<<12):
        ids=[i for i in range(12) if mask>>i&1]
        charge=pfaffian(c_inverse.extract(ids,ids))
        if charge:
            nonzero+=1
        pairs=len(ids)//2
        if not charge:
            derivative=sp.Integer(0)
        else:
            derivative=charge*powers[pairs]
        k=pairs
        first=(k*jets[0]**(k-1)*jets[3]) if k>=1 else F(0)
        mixed=(3*k*(k-1)*jets[0]**(k-2)*jets[1]*jets[2]) if k>=2 else F(0)
        triple=(k*(k-1)*(k-2)*jets[0]**(k-3)*jets[1]**3) if k>=3 else F(0)
        same(derivative, charge*sp.Rational(first+mixed+triple), 'every_local_twelve_coordinate_mass_jet')
        upper=20*sum(F(1,k) for k in range(1,(period+5)//6+1))+60
        check(abs(derivative) <= upper*2**len(ids), 'every_local_source_coefficient_upper_bound')
    check(nonzero==64,'all_local_gaussian_source_degrees_retained')
    return {'fine_period':period,'fine_modes':mode_count,
            'full_retained_coordinates':12*(period//3)**4,
            'local_source_labels':1<<12,'nonzero_local_moments':nonzero,
            'complete_local_covariance_mass_jets':[str(x) for x in jets],
            'complete_local_mass_insertion_third_jet':str(-6*jets[3])}


def graph_parity():
    for size in range(2,9):
        path=[(i,i+1) for i in range(size-1)]
        cycle=path+([(size-1,0)] if size>2 else [(0,1)])
        for edges,vacuum in [(path,False),(cycle,True)]:
            degrees=[sum(i in e for e in edges) for i in range(size)]
            for mask in range(1,2**size-1):
                inside={i for i in range(size) if mask>>i&1}
                internal=sum(i in inside and j in inside for i,j in edges)
                crossing=sum((i in inside)!=(j in inside) for i,j in edges)
                degree_sum=sum(degrees[i] for i in inside)
                check(degree_sum==2*internal+crossing,'complete_cut_degree_identity')
                check((crossing-degree_sum)%2==0,'complete_cut_parity_identity')
                if vacuum:
                    check(crossing>=2 and crossing%2==0,'even_vacuum_cut')
                elif (0 in inside)!=(size-1 in inside):
                    check(crossing%2==1,'odd_physical_source_cut')
            if not vacuum:
                for cut in range(1,size):
                    check(sum((i<cut)!=(j<cut) for i,j in edges)==1,
                          'single_source_backbone_negative_control')

    m=sp.Symbol('m')
    matrix=sp.Matrix([[2,1,0,0],[-1,3,1,0],[0,-1,2,1],[0,0,-1,4]])
    inverse=(matrix+m*sp.eye(4)).inv()
    for order in range(5):
        difference=sp.diff(inverse,m,order)-(-1)**order*sp.factorial(order)*inverse**(order+1)
        check(all(sp.cancel(x)==0 for x in difference),'complete_matrix_mass_chain_identity')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.write==args.check:
        parser.error('Choose exactly one of --write and --check.')
    registry=json.loads((ROOT/'source_registry.json').read_text())
    for source in registry['sources']:
        data=(ROOT/source['local']).read_bytes()
        check(hashlib.sha256(data).hexdigest()==source['sha256'],'source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==source['git_blob'],
              'source_git_blob')
    clifford_and_prices()
    shells_and_boxes()
    print('PASS: full Clifford, thermal shells, exact radius prices and dyadic geometry.',flush=True)
    fixtures=[complete_fourier_fixture(period) for period in [3,6]]
    print('PASS: every fine thermal mode and complete local twelve-component source polynomials.',flush=True)
    graph_parity()
    names=['third_mass_response.md','verify_third_mass_response.py','source_registry.json']
    result={'status':'PASS','author':'ChatGPT, GPT-6 Astra Pro, /root/b08_connected_saturation',
            'human_operator':'Li Botao','exact_checks':sum(COUNT.values()),
            'families':dict(sorted(COUNT.items())),'fixtures':fixtures,
            'scope':'Finite exact checks support the written all-period third-response bounds; no interacting Ward determinant or B08 proof.',
            'sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
            'source_records':len(registry['sources']),'b08_status':'open','accepted_wilson_score':40}
    certificate=ROOT/'third_mass_response_certificate.json'
    if args.write:
        certificate.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        if json.loads(certificate.read_text())!=result:
            raise AssertionError('frozen_certificate_match')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
