#!/usr/bin/env python3
"""Exact full-reference Gram algebra, complete mass coefficients and full grid.

The all-period estimates are proved analytically in the companion note.
The full-grid fixture has N=12,t=5: it checks separated finite algebra,
not the N/3 prescription or an interacting comparison.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(value, family):
    if not bool(value):
        raise AssertionError(family)
    COUNTS[family] += 1


def zero(value, family):
    check(s.cancel(s.expand(value)) == 0, family)


def matrix_zero(matrix, family):
    for value in matrix:
        zero(value, family)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check(len(data) == record['bytes'], 'source_bytes')
        check(hashlib.sha256(data).hexdigest() == record['sha256'], 'source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == record['git_blob'], 'source_git_blob')
        check(record['ref'] == 'e73b5f462ca661f3fee0d7b365915e79d7c921d9',
              'published_parent')
    DETAILS['pinned_sources'] = len(records)


def spin_data():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    gamma = [s.diag(1, 1, -1, -1)]
    gamma += [s.zeros(2).row_join(s.I*p).col_join((-s.I*p).row_join(s.zeros(2)))
              for p in pauli]
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    charge = s.zeros(2).row_join(epsilon).col_join(epsilon.row_join(s.zeros(2)))
    planes = list(combinations(range(4), 2))
    chi = [gamma[i]*gamma[j] for i, j in planes]
    supercurrent = [p*gamma[0] for p in chi]
    return gamma, charge, planes, chi, supercurrent


def complete_source_traces():
    gamma, charge, planes, chi, supercurrent = spin_data()
    for i, j in product(range(4), repeat=2):
        matrix_zero(gamma[i]*gamma[j]+gamma[j]*gamma[i]
                    -2*int(i == j)*s.eye(4), 'complete_clifford')
    matrix_zero(charge.T+charge, 'charge_skew')
    matrix_zero(charge.H*charge-s.eye(4), 'charge_unitary')
    for plane, current in zip(chi, supercurrent):
        matrix_zero(charge.inv()*plane.T*charge+plane, 'original_bivector_transpose')
        matrix_zero(charge.inv()*current.T*charge-gamma[0]*plane,
                    'original_supercurrent_probe_transpose')
    h0, h1, h2, h3, p1, p2, p3, sb, Gp, Gm, H, U, M = s.symbols(
        'h0 h1 h2 h3 p1 p2 p3 sb Gp Gm H U M', real=True)
    half = (h0, h1, h2, h3)
    sine = (None, p1, p2, p3)
    curl = s.zeros(6, 4)
    for label, (i, j) in enumerate(planes):
        if i == 0:
            curl[label, j] = s.I*half[j]*sb
            curl[label, 0] = -h0*sine[j]
        else:
            curl[label, j] = half[j]*sine[i]
            curl[label, i] = -half[i]*sine[j]
    gram = s.expand(curl*curl.T)
    curvature = gram.applyfunc(lambda x: 3*(s.re(x)*Gp+s.I*s.im(x)*Gm))
    Y = M*H*s.eye(4)+U*gamma[0]+s.I*H*sum(
        (sine[i]*gamma[i] for i in range(1, 4)), s.zeros(4))
    E = sum(half[i]**2*sb**2-h0**2*sine[i]**2 for i in range(1, 4))
    B = sum(half[j]**2*sine[i]**2+half[i]**2*sine[j]**2
            for i in range(1, 4) for j in range(i+1, 4))
    expected = {
        ('chi','chi'): [12*(B-E)*M*Gp*H,12*((E+B)*Gp*U+2*B*sb*Gm*H)],
        ('S','chi'): [12*(B-E)*Gp*U,12*(E+B)*M*Gp*H],
        ('chi','S'): [-12*(B-E)*Gp*U,-12*(E+B)*M*Gp*H],
        ('S','S'): [-12*(B-E)*M*Gp*H,-12*((E+B)*Gp*U-2*B*sb*Gm*H)],
    }
    matrices = {'chi':chi,'S':supercurrent}
    for sink_name, probe_name in product(matrices, repeat=2):
        sink, probe = matrices[sink_name], matrices[probe_name]
        for trace_index, trace in enumerate((s.eye(4), gamma[0])):
            result = sum(curvature[a,b]*s.trace(
                trace*sink[a]*Y*charge.inv()*probe[b].T*charge)
                for a,b in product(range(6), repeat=2))
            zero(result-expected[sink_name,probe_name][trace_index],
                 'all_36_plane_pairs_both_source_readouts')
    E0, B0, scalar, temporal = s.symbols('E0 B0 scalar temporal',real=True)
    Y12 = s.kronecker_product(s.eye(3),scalar*s.eye(4)+temporal*gamma[0])
    zero_expected = {
        ('chi','chi'): [12*(B0-E0)*scalar,12*(E0+B0)*temporal],
        ('S','chi'): [12*(B0-E0)*temporal,12*(E0+B0)*scalar],
        ('chi','S'): [-12*(B0-E0)*temporal,-12*(E0+B0)*scalar],
        ('S','S'): [-12*(B0-E0)*scalar,-12*(E0+B0)*temporal],
    }
    for sink_name,probe_name in product(matrices,repeat=2):
        for trace_index,trace in enumerate((s.eye(4),gamma[0])):
            result = 0
            for a,b in product(range(6),repeat=2):
                covariance = ((-E0 if planes[a][0] == 0 else B0)/3
                              if a == b else 0)
                result += covariance*s.trace(
                    s.kronecker_product(s.eye(3),trace*matrices[sink_name][a])
                    *Y12*s.kronecker_product(s.eye(3),charge.inv()
                                             *matrices[probe_name][b].T*charge))
            zero(result-zero_expected[sink_name,probe_name][trace_index],
                 'full_twelve_coordinate_harmonic_trace')
    DETAILS['complete_source_trace_inventory'] = {
        'source_pairs':4,'readouts_per_pair':2,'plane_pairs_per_readout':36,
        'spinor_coordinates':4,'color_coordinates':3,'harmonic_endpoint_coordinates':12}


def difference_and_polynomials():
    cb,sb,cf,sf2,Gp,Gm,H,U,E,B,M,mu = s.symbols(
        'cb sb cf sf2 Gp Gm H U E B M mu',real=True)
    def shifted(expr,sign):
        return s.expand(expr.subs({Gp:cb*Gp-sign*sb*Gm,
                                  Gm:cb*Gm-sign*sb*Gp,
                                  H:cf*H-sign*U,
                                  U:cf*U-sign*sf2*H},simultaneous=True))
    def difference(expr):
        return s.expand((shifted(expr,1)-shifted(expr,-1))/2)
    V=sb**2*cf**2+cb**2*sf2
    zero(difference(difference(Gp*U))-(V*Gp*U+2*sb*cb*cf*sf2*Gm*H),
         'both_centered_differences_Gplus_U')
    zero(difference(difference(Gm*H))-(V*Gm*H+2*sb*cb*cf*Gp*U),
         'both_centered_differences_Gminus_H')
    ss=-12*((E+B)*Gp*U-2*B*sb*Gm*H)
    c2=12*((E+B)*Gp*U+2*B*sb*Gm*H)
    s2=difference(12*(E+B)*M*Gp*H)
    first=(E+B)*(V-2*mu*M*cb+mu**2)-4*B*sb**2*cb*cf
    second=(E+B)*cf*(cb*sf2-mu*M)-B*(V-mu**2)
    residual=-difference(difference(ss))+2*mu*s2+mu**2*c2
    zero(residual-12*(first*Gp*U+2*sb*second*Gm*H),
         'complete_shifted_divergence_selfcorrelation')
    check(s.expand(difference(difference(ss))+2*mu*s2+mu**2*c2
                   -12*(first*Gp*U+2*sb*second*Gm*H)) != 0,
          'wrong_second_difference_sign_negative_control')

    mass,w,power2,power3=s.symbols('mass w power2 power3',real=True)
    v=s.symbols('v0:3',real=True)
    original_E=(sum(v)+2)*sum((1-v[i]/2)*sum(v[j] for j in range(3) if j!=i)
                             for i in range(3))
    original_B=sum((1-v[j]/2)*v[i]*(2-v[i])
                   +(1-v[i]/2)*v[j]*(2-v[j]) for i,j in combinations(range(3),2))
    E_symmetric=(w+2)*(2*w-w**2/2+power2/2)
    B_symmetric=4*w-w**2-power2+(w*power2-power3)/2
    substitution={w:sum(v),power2:sum(x*x for x in v),power3:sum(x**3 for x in v)}
    zero(original_E-E_symmetric.subs(substitution,simultaneous=True),'complete_electric_strength')
    zero(original_B-B_symmetric.subs(substitution,simultaneous=True),'complete_magnetic_strength')
    # Positive coefficient identities imply the full-cube inequalities.
    zero(sum(v)**2-sum(x*x for x in v)-2*sum(v[i]*v[j] for i,j in combinations(range(3),2)),
         'complete_square_power_bound')
    difference_cube=s.Poly(s.expand(sum(v)**3-sum(x**3 for x in v)),*v)
    for _,coefficient in difference_cube.terms():
        check(coefficient>=0,'complete_cube_power_bound')
    a=1+mass;b=a+w;actual_cb=1+w
    actual_cf=(b*b+1+2*w-power2)/(2*b)
    substitution={cb:actual_cb,sb**2:w*(w+2),cf:actual_cf,
                  sf2:actual_cf**2-1,E:E_symmetric,B:B_symmetric,
                  M:b-actual_cf,mu:(a-1/a)/2}
    actual_first=s.factor(first.subs(substitution,simultaneous=True))
    actual_second=s.factor(second.subs(substitution,simultaneous=True))
    expected_rows=[
        [368128,834048,3436928,785920,647744,37408,2240,0,0],
        [2395520,5772992,27796672,8776544,9943904,1223936,94000,4832,160]]
    expected_budgets=[[2404352,8445696,1374784],[16337024,73146432,22533664]]
    inventories=[]
    for number,(expr,expected_denominator) in enumerate([
            (actual_first,8*a*a*b*b),(actual_second,16*a*a*b**3)]):
        numerator,denominator=s.fraction(expr)
        zero(denominator-expected_denominator,'complete_rational_denominator')
        polynomial=s.Poly(numerator,mass,w,power2,power3)
        check(len(polynomial.terms())==[161,259][number],'complete_polynomial_monomial_count')
        rows=[0]*9
        inventory=[]
        for powers,coefficient in polynomial.terms():
            i,j,k,l=powers
            check(i+2*j+4*k+6*l>=8,'every_numerator_monomial_weight')
            spatial=j+2*k+3*l
            target=4 if i<2 else (3 if i<4 else 2)
            check(spatial>=target,'every_global_spatial_power')
            rows[i]+=abs(coefficient)*6**(spatial-target)
            inventory.append({'powers':list(powers),'coefficient':int(coefficient)})
        check(rows==expected_rows[number],'every_exact_coefficient_row')
        budgets=[2*sum(rows[:2]),2*sum(rows[2:4]),2*sum(rows[4:])]
        check(budgets==expected_budgets[number],'complete_denominator_series_budget')
        for budget in budgets:
            check(budget<10**(7+number),'outward_coefficient_rounding')
        leading=sum(coefficient*mass**powers[0]*w**powers[1]*power2**powers[2]*power3**powers[3]
                    for powers,coefficient in polynomial.terms()
                    if powers[0]==0 and sum(a*b for a,b in zip(powers,(1,2,4,6)))==8)
        expected_leading=[16*w*power3+32*w*w*power2+16*w**4,
                          16*w*power3-16*power2**2][number]
        zero(leading-expected_leading,'exact_zero_mass_leading_numerator')
        inventories.append({'coefficient':number+1,'mass_row_budgets':list(map(int,rows)),
                            'post_denominator_budgets':list(map(int,budgets)),
                            'full_numerator_monomials':inventory})
    check(s.Rational(1)-s.Rational(1,2592)-s.Rational(1,60)>s.Rational(1,2),
          'all_period_mass_denominator_series_domain')
    check(s.Rational(1,2592)+s.Rational(1,60)<1,'complete_mass_polynomial_domain')
    DETAILS['exact_rational_coefficient_inventory']=inventories


def exact_constants_and_quotients():
    q=s.symbols('q')
    function=q/(1-q)
    moments={0:s.Integer(2)}
    for power in range(1,11):
        function=s.factor(q*s.diff(function,q))
        moments[power]=function.subs(q,s.Rational(2,3))
    check(moments[9]==3021538686 and moments[10]==74520313230,'new_exact_shell_moments')
    C={r:32**r*(24*moments[r+2]+2*moments[r]) for r in range(1,9)}
    expected=[170880,53882880,21252931584,10061611008000,
              5557831965081600,3508782788121722880,
              2492136802948516675584,1966762164543753604300800]
    for r in range(1,9):
        check(C[r]==expected[r-1],'complete_spatial_moment_constant')
    total=(240000000*C[3]+120000000*C[5]+60000000*C[7]
           +9600000000*C[4]+4800000000*C[6]+2400000000*C[8])
    check(total==4720395566034104947782451200000000,'full_residual_integer_constant')
    check(total<10**34,'full_residual_outward_bound')
    check(12288*C[6]+2688*C[5]==43130862352761870090240,
          'zero_mass_mixed_response_exact_constant')
    check(12288*C[6]+2688*C[5]<5*10**22,'zero_mass_mixed_response_bound')
    check(s.Rational(64*10**27*10**34*1250000**2,99**2)
          ==s.Rational(10**75,9801),'complete_positive_gram_ratio_constant')
    check(s.Rational(10**75,9801)<2*10**71,'gram_ratio_outward_bound')
    check(s.Rational(4,3)*s.Rational(2592,2591)<2,'real_mass_exponent_price')
    check(s.Rational(2*10**71,10**72)==s.Rational(1,5)<s.Rational(1,4),
          'explicit_gram_threshold')
    check(10**18>=10**17,'threshold_contains_previous_wronskian_domain')
    check(32*10**18*(4*10**43+10**36)<2*10**63,'complete_gram_coefficient_product')
    check(2*(4*10**9)*(9*10**14)<10**25,'complete_wronskian_coefficient_product')
    check(s.Rational(10**25*1250000,99)*s.Rational(2592,2591)<2*10**29,
          'relative_wronskian_series_price')
    check(s.Rational(2,3)*s.Rational(2592,2591)<1,'relative_wronskian_exponent_price')
    check(s.Rational(2*10**63*1250000**2,99**2)<4*10**71,
          'quotient_response_numerator_price')
    m=s.symbols('m',real=True)
    numerator=s.Function('numerator')(m)
    wronskian=s.Function('wronskian')(m)
    first=s.diff(numerator,m)/wronskian**2-2*numerator*s.diff(wronskian,m)/wronskian**3
    second=(s.diff(numerator,m,2)/wronskian**2
            -4*s.diff(numerator,m)*s.diff(wronskian,m)/wronskian**3
            -2*numerator*s.diff(wronskian,m,2)/wronskian**3
            +6*numerator*s.diff(wronskian,m)**2/wronskian**4)
    zero(s.diff(numerator/wronskian**2,m)-first,'full_first_quotient_rule')
    zero(s.diff(numerator/wronskian**2,m,2)-second,'all_four_second_quotient_terms')
    budget=s.symbols('budget',nonnegative=True)
    zero(4+2*4*budget-4*(1+2*budget),'first_quotient_complete_price')
    zero(32+4*4*4*budget+2*32*budget+6*16*budget**2
         -32*(1+4*budget+3*budget**2),'second_quotient_complete_price')
    zero(32*(1+2*budget)**2-32*(1+4*budget+3*budget**2)-32*budget**2,
         'second_quotient_outward_price')
    c1,c2,s2,norm,mu=s.symbols('c1 c2 s2 norm mu',real=True)
    zero(c2*(norm+2*mu*s2+mu**2*c2)-(s2+mu*c2)**2-c2*norm+s2**2,
         'full_reference_shift_invariance')
    partition=s.symbols('partition',nonzero=True,real=True)
    gram=(c2*c2-c1*c1)*(c2*norm-s2*s2)
    zero(gram.subs({z:partition*z for z in [c1,c2,s2,norm]},simultaneous=True)
         -partition**4*gram,'full_four_copy_partition_homogeneity')
    x=s.symbols('x0:3',real=True)
    zero(sum(z*z for z in x)*sum(z**6 for z in x)-sum(z**4 for z in x)**2
         -sum(x[i]**2*x[j]**2*(x[i]**2-x[j]**2)**2
              for i,j in combinations(range(3),2)),
         'complete_positive_limiting_cross_coefficient')
    radius=s.symbols('radius',positive=True)
    zero((sum(z*z for z in x)**4+2*sum(z*z for z in x)**2*sum(z**4 for z in x)
          +sum(z*z for z in x)*sum(z**6 for z in x)).subs(
              {x[0]:radius,x[1]:0,x[2]:0})-4*radius**8,
         'strict_positive_axial_limit_contribution')
    DETAILS['complete_shell_constants']={str(r):int(C[r]) for r in range(1,9)}
    DETAILS['residual_integer_constant']=int(total)


# Exact real field Q(sqrt(3)), and all Taylor coefficients through order two.
# No floating-point decision occurs in the complete 12^3 spatial-grid fixture.
FIELD=s.QQ.algebraic_field(s.sqrt(3))
FZERO=FIELD.zero
FONE=FIELD.one


class Jet:
    __slots__=('c',)
    def __init__(self,value=0):
        if isinstance(value,Jet): self.c=value.c
        elif isinstance(value,(tuple,list)):
            self.c=tuple(FIELD.convert(x) for x in value)
            if len(self.c)!=3: raise ValueError('three complete mass coefficients')
        else: self.c=(FIELD.convert(value),FZERO,FZERO)
    def __add__(self,other):
        other=Jet(other);return Jet(tuple(a+b for a,b in zip(self.c,other.c)))
    __radd__=__add__
    def __neg__(self): return Jet(tuple(-x for x in self.c))
    def __sub__(self,other): return self+-Jet(other)
    def __rsub__(self,other): return Jet(other)+-self
    def __mul__(self,other):
        other=Jet(other)
        return Jet(tuple(sum((self.c[k]*other.c[n-k] for k in range(n+1)),FZERO)
                         for n in range(3)))
    __rmul__=__mul__
    def inverse(self):
        values=[FONE/self.c[0]]
        for n in range(1,3):
            values.append(-sum((self.c[k]*values[n-k] for k in range(1,n+1)),FZERO)
                          /self.c[0])
        return Jet(values)
    def __truediv__(self,other): return self*Jet(other).inverse()
    def __rtruediv__(self,other): return Jet(other)*self.inverse()
    def __pow__(self,power):
        if power<0:return self.inverse()**(-power)
        result=Jet(1)
        for _ in range(power):result=result*self
        return result


def jet_zero(value,family):
    for coefficient in Jet(value).c:
        check(coefficient==FZERO,family)


def chebyshev(value,period):
    T=[Jet(1),Jet(value)]
    U=[Jet(0),Jet(1)] # index j represents U_(j-1).
    for n in range(2,period+1): T.append(2*value*T[-1]-T[-2])
    for n in range(2,period+1): U.append(2*value*U[-1]-U[-2])
    return T,U


def continued(values,time,boundary):
    winding,reduced=divmod(time,len(values))
    return boundary**(winding%2)*values[reduced]


def exact_field_sign(value):
    coefficients=list(value.to_list())
    if not coefficients:return 0
    constant=coefficients[-1]
    radical=coefficients[-2] if len(coefficients)>1 else s.QQ.zero
    if not radical:return (constant>0)-(constant<0)
    if not constant:return (radical>0)-(radical<0)
    if constant>0 and radical>0:return 1
    if constant<0 and radical<0:return -1
    difference=constant*constant-3*radical*radical
    return ((difference>0)-(difference<0))*(1 if constant>0 else -1)


def complete_spatial_grid_and_contacts():
    period,time=12,5
    cosines=[s.Integer(1),s.sqrt(3)/2,s.Rational(1,2),s.Integer(0),
             s.Rational(-1,2),-s.sqrt(3)/2,s.Integer(-1)]
    classes=[0,1,2,3,4,5,6,5,4,3,2,1]
    multiplicities=Counter(tuple(sorted(classes[n] for n in momentum))
                           for momentum in product(range(period),repeat=3))
    check(sum(multiplicities.values())==period**3,'all_original_spatial_momenta')
    check(len(multiplicities)==84,'complete_symmetry_multiplicities')
    totals={name:FZERO for name in ['c1','c2','dc1','dc2','s1','s2','norm']}
    tested_zero_contact=False
    for key,multiplicity in sorted(multiplicities.items()):
        v=[Jet(1-FIELD.from_sympy(cosines[index])) for index in key]
        w=sum(v,Jet(0));p2=sum((x*x for x in v),Jet(0));p3=sum((x**3 for x in v),Jet(0))
        S2=2*w-p2;cb=1+w;sb2=w*(w+2)
        E=(w+2)*(2*w-w*w/2+p2/2)
        B=4*w-w*w-p2+(w*p2-p3)/2
        if key!=(0,0,0):
            Tb,Ub=chebyshev(cb,period)
            G=[(Ub[period-t]+Ub[t])/(2*(Tb[period]-1)) for t in range(period)]
            R=[Jet(0)]+[(Tb[period-t]-Tb[t])/(2*(Tb[period]-1))
                         for t in range(1,period)]
            for t in range(period):
                jet_zero(2*cb*G[t]-continued(G,t+1,1)-continued(G,t-1,1)
                         -int(t==0),'all_periodic_boson_time_contacts')
        for mass in [s.Rational(-1,2592),s.Integer(0),s.Rational(1,2592)]:
            m=Jet((mass,1,0));a=1+m;b=a+w;cf=(b*b+1+S2)/(2*b);sf2=cf*cf-1
            mu=(a-1/a)/2;scalar=b-cf
            Tf,Uf=chebyshev(cf,period)
            H=[(Uf[period-t]-Uf[t])/(2*b*(Tf[period]+1)) for t in range(period)]
            U=[Jet(0)]+[(Tf[period-t]+Tf[t])/(2*b*(Tf[period]+1))
                         for t in range(1,period)]
            V=[scalar*H[t]+int(t==0)/(2*b) for t in range(period)]
            for t in range(period):
                jet_zero(2*b*cf*H[t]-b*(continued(H,t+1,-1)+continued(H,t-1,-1))
                         -int(t==0),'all_antiperiodic_scalar_inverse_mass_coefficients')
                avV=(continued(V,t+1,-1)+continued(V,t-1,-1))/2
                dV=(continued(V,t+1,-1)-continued(V,t-1,-1))/2
                avU=(continued(U,t+1,-1)+continued(U,t-1,-1))/2
                dU=(continued(U,t+1,-1)-continued(U,t-1,-1))/2
                avH=(continued(H,t+1,-1)+continued(H,t-1,-1))/2
                dH=(continued(H,t+1,-1)-continued(H,t-1,-1))/2
                # All four full Clifford coefficients of D_W Y=I.
                jet_zero(b*V[t]+S2*H[t]-avV+dU-int(t==0),
                         'full_dirac_scalar_coefficient_all_modes')
                jet_zero(b*U[t]-avU+dV,'full_dirac_temporal_coefficient_all_modes')
                jet_zero(b*H[t]-V[t]-avH,'full_dirac_spatial_coefficient_all_modes')
                jet_zero(U[t]+dH,'full_dirac_mixed_clifford_coefficient_all_modes')
            if not tested_zero_contact:
                omitted=V[0]-1/(2*b)
                failed=b*omitted+S2*H[0]-(continued(V,1,-1)+continued(V,-1,-1))/2
                failed+=(continued(U,1,-1)-continued(U,-1,-1))/2-1
                check(any(coefficient!=FZERO for coefficient in failed.c),
                      'omitted_inverse_contact_negative_control')
                tested_zero_contact=True

            if key==(0,0,0):
                def c1(t):return -12*scalar*H[t]/period
                def c2(t):return 36*U[t]/period
                def s1_before(t):return -12*U[t]/period
                def s2_before(t):return 36*scalar*H[t]/period
                def ss(t):return -36*U[t]/period
            else:
                def c1(t):return 12*(B-E)*scalar*G[t]*H[t]
                def c2(t):return 12*((E+B)*G[t]*U[t]+2*B*R[t]*H[t])
                def s1_before(t):return 12*(B-E)*G[t]*U[t]
                def s2_before(t):return 12*(E+B)*scalar*G[t]*H[t]
                def ss(t):return -12*((E+B)*G[t]*U[t]-2*B*R[t]*H[t])
            s1=(s1_before(time+1)-s1_before(time-1))/2
            s2=(s2_before(time+1)-s2_before(time-1))/2
            norm=-(ss(time+2)-2*ss(time)+ss(time-2))/4
            residual=norm+2*mu*s2+mu*mu*c2(time)
            if key==(0,0,0):
                jet_zero(s2+mu*c2(time),'complete_harmonic_mixed_cancellation')
                jet_zero(residual,'complete_harmonic_selfnorm_mass_cancellation')
            else:
                VV=sb2*cf*cf+cb*cb*sf2
                first=(E+B)*(VV-2*mu*scalar*cb+mu*mu)-4*B*sb2*cb*cf
                second=(E+B)*cf*(cb*sf2-mu*scalar)-B*(VV-mu*mu)
                jet_zero(residual-12*(first*G[time]*U[time]+2*second*R[time]*H[time]),
                         'complete_actual_grid_residual_and_mass_coefficients')
            if mass==0:
                values={'c1':c1(time),'c2':c2(time),
                        'dc1':(c1(time+1)-c1(time-1))/2,
                        'dc2':(c2(time+1)-c2(time-1))/2,
                        's1':s1,'s2':s2,'norm':norm}
                for name,value in values.items():
                    totals[name]+=FIELD.convert(s.Rational(multiplicity,period**3))*value.c[0]
    c1,c2=totals['c1'],totals['c2']
    wronskian=c1*totals['dc1']-c2*totals['dc2']
    bracket=c2*totals['norm']-totals['s2']**2
    gram=(c2*c2-c1*c1)*bracket
    signed=c2*totals['s1']-c1*totals['s2']
    for value in [c2,c2*c2-c1*c1,totals['norm'],bracket,gram,wronskian]:
        check(exact_field_sign(value)>0,'complete_reference_fixture_positive_quantity')
    check(exact_field_sign(gram-signed*signed)>=0,'complete_reference_fixture_gram_inequality')
    DETAILS['complete_spatial_grid_fixture']={
        'period':period,'time':time,'spatial_modes':period**3,
        'thermal_modes_per_spatial_mode':period,'full_fine_majorana_coordinates':12*period**4,
        'complete_symmetry_classes':len(multiplicities),'mass_centers':['-1/2592','0','1/2592'],
        'mass_coefficient_orders':[0,1,2],
        'all_temporal_contacts':True,'all_spatial_mode_multiplicities_retained':True,
        'exact_full_gram_ratio_less_than_one_quarter':exact_field_sign(4*gram-wronskian*wronskian)<0,
        'scope':'Complete N=12,t=5 separated reference algebra; not the N/3 theorem or an interacting estimate.'}


def run():
    sources()
    complete_source_traces()
    difference_and_polynomials()
    exact_constants_and_quotients()
    complete_spatial_grid_and_contacts()
    return {'status':'PASS','author':'ChatGPT, GPT-6 Astra Pro, /root/b08_reference_response',
            'human_operator':'Li Botao','accepted_wilson_score':40,'b08_status':'open',
            'scope':'Complete fixed-period compact-reference Gram comparison and two real mass responses; no interacting spectral gap, clustering, coarse comparison or critical trajectory.',
            'arithmetic':'Exact integer, rational, Gaussian-rational and Q(sqrt(3)) arithmetic; no floating-point decisions',
            'checks':dict(COUNTS),'exact_checks':sum(COUNTS.values()),'details':DETAILS,
            'sha256':{name:digest(ROOT/name) for name in
                      ['complete_reference_gram.md','verify_complete_reference_gram.py','source_registry.json']}}


def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true')
    group.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=run()
    path=ROOT/'complete_reference_gram_certificate.json'
    if args.write:path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        if json.loads(path.read_text())!=result:raise AssertionError('frozen certificate differs')
    print(json.dumps({'status':'PASS','exact_checks':result['exact_checks'],
                      'sources':result['details']['pinned_sources'],
                      'full_spatial_grid':result['details']['complete_spatial_grid_fixture']},sort_keys=True))


if __name__=='__main__':main()
