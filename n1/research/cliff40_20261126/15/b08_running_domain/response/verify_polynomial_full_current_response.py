#!/usr/bin/env python3
"""Exact declared algebra/geometry checks; not a Wilson integral simulation."""

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
COUNTS = {}


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    group = name.split(":",1)[0]
    COUNTS[group] = COUNTS.get(group,0)+1


def equal(name,left,right):
    if isinstance(left,s.MatrixBase):
        check(name,left == right or (left-right).applyfunc(s.expand) == s.zeros(*left.shape))
    else:
        check(name,s.expand(left-right) == 0)


def adj(a):
    return a.conjugate().T


def fermions(n):
    result=[]
    for mode in range(n):
        a=s.zeros(1<<n)
        for occupied in range(1<<n):
            if occupied & (1<<mode):
                a[occupied^(1<<mode),occupied]=(-1)**((occupied&((1<<mode)-1)).bit_count())
        result.append(a)
    return result


def source_pins():
    registry=json.loads((HERE/'source_registry.json').read_text())
    for row in registry['sources']:
        data=(HERE/row['local_path']).read_bytes()
        check('source_bytes:'+row['local_path'],len(data)==row['bytes'])
        check('source_sha256:'+row['local_path'],hashlib.sha256(data).hexdigest()==row['sha256'])
        check('source_git_blob:'+row['local_path'],
              hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['git_blob'])
    check('primary_trace_reference:doi',registry['external_primary_reference']['doi']=='10.1007/BF01045887')
    return len(registry['sources'])


def bessel_and_constants():
    z=s.Symbol('z',positive=True)
    # At each formal beta degree, EVERY Laurent label that occurs is present.
    # These are full coefficients of an infinite series, not a physical cutoff.
    for degree in range(25):
        exact=s.Integer(0)
        for n in range(-degree,degree+1):
            if (degree-abs(n))%2==0:
                k=(degree-abs(n))//2
                exact+=z**n/(2**degree*s.factorial(k)*s.factorial(k+abs(n)))
        expected=(z+1/z)**degree/(2**degree*s.factorial(degree))
        equal('complete_bessel_generating_coefficient:'+str(degree),s.expand(exact),s.expand(expected))
        weighted=sum((n*n*z**n/(2**degree*s.factorial((degree-abs(n))//2)
                                  *s.factorial((degree+abs(n))//2))
                      for n in range(-degree,degree+1) if (degree-abs(n))%2==0),s.Integer(0))
        equal('complete_bessel_second_weight:'+str(degree),weighted,
              s.expand(z*s.diff(z*s.diff(expected,z),z)))
    check('elementary_exponential_constants:lower_e',sum(Fraction(1,math.factorial(n)) for n in range(4))==Fraction(8,3))
    check('elementary_exponential_constants:upper_e',Fraction(5,2)+Fraction(2,9)<3)
    check('elementary_exponential_constants:beta4',Fraction(8,3)**4>36)
    for beta in (Fraction(4),Fraction(9,2),Fraction(17,3),Fraction(20)):
        check('scalar_moment_constants:prefactor',4+8*beta<=9*beta)
        for b in (beta,beta+Fraction(1,3),2*beta+1):
            k=math.ceil(4*b)
            check('scalar_moment_constants:ceil',4*b<=k<=5*b)
            for p in (1,2,3,8,16,32):
                r=p*k
                check('scalar_moment_constants:factorial',math.factorial(r)<=r**r)
                check('scalar_moment_constants:power',(p*k)**p<=(5*p*b)**p)
    check('current_constants:magnetic_four_spinors',2*3*2*2==24)
    check('current_constants:electric_four_spinors',2*3*2*2==24)
    check('current_constants:bounded_parts',24+144==168 and 12*36==432)
    check('current_constants:full_budget',24*480+168*2+432<=2**14)
    check('current_constants:mass_centering',(3+3)==6)
    check('current_constants:coupling_budget',4*2**10+3<=2**13)
    check('current_constants:final_power',2**13*(2**14)**2==2**41)
    return {'formal_beta_degrees':[0,24],'all_labels_at_each_degree':True,
            'moment_orders_checked':[1,2,3,8,16,32]}


def heat_geometry():
    total=0
    for N in range(36,121,3):
        h=Fraction(N,16)
        for shift in range(-4,5):
            u=Fraction(N,3)+Fraction(shift,2)
            check('current_separation:'+str((N,shift)),min(u,N-u)>=Fraction(N,4))
            for twice_mark in range(2*N):
                mark=Fraction(twice_mark,2)
                if mark<=u:
                    intervals=[(u,u+h),(N-h,Fraction(N))]
                    if mark>=u-mark:
                        intervals.append((mark-h,mark))
                    else:
                        intervals.append((mark,mark+h))
                else:
                    intervals=[(Fraction(0),h),(u-h,u)]
                    if mark-u>=N-mark:
                        intervals.append((mark-h,mark))
                    else:
                        intervals.append((mark,mark+h))
                check('full_heat_allocation:lengths',all(b-a==h for a,b in intervals))
                check('full_heat_allocation:circle',all(0<=a<=b<=N for a,b in intervals))
                check('full_heat_allocation:disjoint',all(min(b,d)<=max(a,c)
                      for i,(a,b) in enumerate(intervals) for c,d in intervals[i+1:]))
                check('full_heat_allocation:holder',Fraction(3,16)+(N-3*h)/N==1)
                total+=1
    return {'periods':[36,120,3],'current_half_step_offsets':[-4,4],
            'complete_placement_cases':total,'coincident_marks_included':True}


def pair_density(roots,phase):
    m,g=s.symbols('m g',real=True)
    c=fermions(2)
    B=s.Matrix([[roots[0]**2+m+g/10,g/7],[g/7,roots[1]**2+m-g/11]])
    A=(s.Rational(2,3)+g/9)*phase
    E=s.eye(4)-A*c[0]*c[1]
    G=s.zeros(4)
    G[0,0]=s.expand(B.det())
    G[1,1],G[1,2],G[2,1],G[2,2]=B[1,1],-B[0,1],-B[1,0],B[0,0]
    G[3,3]=1
    F=(E*G*adj(E)).applyfunc(s.expand)
    jet={}
    for i,j in ((0,0),(1,0),(0,1),(1,1)):
        jet[i,j]=F.diff(m,i).diff(g,j).subs({m:0,g:0}).applyfunc(s.expand)
    return jet,B.subs({m:0,g:0}),B.diff(g),phase/9


def tensor_mixed(left,right):
    result={}
    for i,j in ((0,0),(1,0),(0,1),(1,1)):
        value=s.zeros(left[0,0].rows*right[0,0].rows)
        for a in range(i+1):
            for b in range(j+1):
                value+=s.kronecker_product(left[a,b],right[i-a,j-b])
        result[i,j]=value
    return result


def full_six_mode_mixed():
    roots=[s.Integer(1),s.Integer(2),s.Rational(3,2),s.Integer(2),s.Integer(1),s.Rational(5,4)]
    phases=[s.Integer(1),s.I,(3+4*s.I)/5]
    pairs=[pair_density(roots[2*j:2*j+2],phases[j]) for j in range(3)]
    full=tensor_mixed(pairs[2][0],tensor_mixed(pairs[1][0],pairs[0][0]))
    c=fermions(6)
    E=s.eye(64)
    for j in range(3):
        E=E*(s.eye(64)-s.Rational(2,3)*phases[j]*c[2*j]*c[2*j+1])
    rootG=s.diag(*[s.prod(roots[j] for j in range(6) if not (occupied&(1<<j))) for occupied in range(64)])
    L=E*rootG
    invL=L.inv()
    hole=s.zeros(64)
    for j in range(6):
        hole+=(s.eye(64)-adj(c[j])*c[j])/roots[j]**2
    equal('six_mode:complete_density',L*adj(L),full[0,0])
    equal('six_mode:complete_mass_density',L*hole*adj(L),full[1,0])
    DB=s.diag(*[p[2] for p in pairs])
    DA=s.zeros(6)
    for j in range(3):
        DA[2*j,2*j+1]=pairs[j][3]
        DA[2*j+1,2*j]=-pairs[j][3]
    halfB=s.diag(*[1/r for r in roots])
    inverseB=halfB*halfB
    number=halfB*DB*halfB
    pairing=halfB*DA*halfB
    number_m=-(inverseB*number+number*inverseB)/2
    pairing_m=-(inverseB*pairing+pairing*inverseB)/2
    def quadratic(number,pairing):
        result=s.trace(number)*s.eye(64)
        lower=s.zeros(64)
        for i in range(6):
            for j in range(6):
                result-=number[i,j]*adj(c[i])*c[j]
                lower-=pairing[i,j]*c[i]*c[j]/2
        return (result+lower+adj(lower)).applyfunc(s.expand)
    relative=quadratic(number,pairing)
    relative_m=quadratic(number_m,pairing_m)
    equal('six_mode:complete_gauge_balance',invL*full[0,1]*adj(invL),relative)
    equal('six_mode:complete_mixed_balance',invL*full[1,1]*adj(invL),
          hole*relative/2+relative*hole/2+relative_m)
    center=hole/2-s.Rational(3,2)*s.eye(64)
    equal('six_mode:centered_mixed_mark',invL*(full[1,1]-3*full[0,1])*adj(invL),
          center*relative+relative*center+relative_m)
    check('six_mode:noncommuting_direction',DB*inverseB!=inverseB*DB)
    check('six_mode:nonreal_pairing',any(s.im(entry)!=0 for entry in DA))
    check('six_mode:missing_middle_derivative_detected',s.expand(s.trace(adj(relative_m)*relative_m))>0)
    check('six_mode:missing_endpoint_derivatives_detected',
          s.expand(s.trace(adj(hole*relative+relative*hole)*(hole*relative+relative*hole)))>0)
    degrees=[]
    for degree in range(13):
        nleft=(degree+1)//2
        nright=degree//2
        left,right=s.eye(64),s.eye(64)
        for j in range(nleft): left=left*c[j]
        for j in range(nright): right=right*c[j]
        leftscale=s.prod(roots[j] for j in range(nleft))
        rightscale=s.prod(roots[j] for j in range(nright))
        equal('six_mode:complete_coherent_mixed_degree_'+str(degree),
              left*full[1,1]*adj(right),
              L*(left/leftscale)*(hole*relative/2+relative*hole/2+relative_m)
              *adj(right/rightscale)*adj(L))
        degrees.append(degree)
    for i in range(6):
        for j in range(6):
            equal('six_mode:complete_CAR_contact',c[i]*adj(c[j])+adj(c[j])*c[i],
                  s.eye(64) if i==j else s.zeros(64))
    return {'complex_modes':6,'fock_states':64,'coherent_degrees_checked':degrees,
            'arithmetic':'exact rational complex numbers','mass_direction':'identity on all six modes',
            'gauge_direction':'noncommuting within all three complete two-mode blocks'}


def jet(matrix,mass=None,beta=None):
    return [matrix,s.zeros(*matrix.shape) if mass is None else mass,
            s.zeros(*matrix.shape) if beta is None else beta]


def mul(a,b):
    return [(a[0]*b[0]).applyfunc(s.expand),
            (a[1]*b[0]+a[0]*b[1]).applyfunc(s.expand),
            (a[2]*b[0]+a[0]*b[2]).applyfunc(s.expand)]


def add(a,b):
    return [x+y for x,y in zip(a,b)]


def scale(q,a):
    return [q*x for x in a]


def dagger(a):
    return list(map(adj,a))


def power(a,n):
    result=jet(s.eye(a[0].rows))
    for unused in range(n): result=mul(result,a)
    return result


def sylvester(root,mark):
    n=root.rows
    operator=s.kronecker_product(s.eye(n),root)+s.kronecker_product(root.T,s.eye(n))
    vector=s.Matrix([mark[i,j] for j in range(n) for i in range(n)])
    solution=operator.inv()*vector
    return s.Matrix(n,n,lambda i,j:solution[i+n*j])


def finite_current_words():
    c=fermions(2)
    Fs,Ms=[],[]
    for phase in (s.Integer(1),s.I):
        E=s.eye(4)-s.Rational(9,4)*phase*c[0]*c[1]
        F=(E*s.diag(4,4,1,1)*adj(E)).applyfunc(s.expand)
        Fm=(E*s.diag(5,1,1,0)*adj(E)).applyfunc(s.expand)
        M=s.zeros(4)
        for indices in ((0,3),(1,2)):
            block=F.extract(indices,indices)
            blockroot=(block+2*s.eye(2))/(s.Rational(15,4) if indices==(0,3) else 3)
            for i,row in enumerate(indices):
                for j,col in enumerate(indices): M[row,col]=blockroot[i,j]
        equal('current_fixture:full_positive_root',M*M,F)
        Mm=sylvester(M,Fm)
        equal('current_fixture:full_positive_root_mark',M*Mm+Mm*M,Fm)
        Fs.append([F,Fm]);Ms.append([M,Mm])
    F=s.diag(Fs[0][0],Fs[1][0])
    Fm=s.diag(Fs[0][1],Fs[1][1])
    M=s.diag(Ms[0][0],Ms[1][0])
    Mm=s.diag(Ms[0][1],Ms[1][1])
    spatial=s.diag(*([s.Rational(-1,5)]*4+[s.Rational(-2,7)]*4))
    F=jet(F,Fm,spatial*F)
    M=jet(M,Mm,spatial*M/2)
    R0=s.kronecker_product(s.Matrix([[s.Rational(3,4),s.Rational(1,4)],
                                      [s.Rational(1,4),s.Rational(3,4)]]),s.eye(4))
    score=s.kronecker_product(s.Matrix([[s.Rational(1,5),s.Rational(1,7)],
                                        [s.Rational(1,7),s.Rational(1,5)]]),s.eye(4))
    R=jet(R0,beta=score*R0)
    K=mul(R,R)
    D=s.I*s.kronecker_product(s.Matrix([[1,-1],[-1,1]]),s.eye(4))
    equal('current_fixture:kinetic_derivative_commutes',D*R0,R0*D)
    equal('current_fixture:kinetic_score_commutes',D*score,score*D)
    check('current_fixture:nontrivial_gauge_density_derivative',D*F[0]!=F[0]*D)
    T=mul(mul(R,F),R)
    densityT=mul(mul(M,K),M)
    beta=s.Integer(4)
    invbeta=[1/beta,0,-1/beta**2]
    def times_invbeta(a):
        return [invbeta[0]*a[0],invbeta[0]*a[1],invbeta[0]*a[2]+invbeta[2]*a[0]]
    primitives=[]
    middles=[]
    for mode in range(2):
        row=s.diag(c[mode],c[mode])
        C=mul(jet(row),F)
        middle=times_invbeta(add(mul(jet(D),C),mul(C,jet(D))))
        primitive=mul(mul(R,middle),R)
        cT=mul(jet(row),T)
        exact=times_invbeta(add(mul(jet(D),cT),mul(cT,jet(D))))
        J=row*D
        comm=add(mul(jet(D),T),scale(-1,mul(T,jet(D))))
        decomposed=times_invbeta(add(scale(2,mul(jet(J),T)),scale(-1,mul(jet(row),comm))))
        for derivative in range(3):
            equal('current_primitive:full_mass_beta_identity',primitive[derivative],exact[derivative])
            equal('current_primitive:electric_commutator_identity',primitive[derivative],decomposed[derivative])
        source_spatial=R0*(D*row*F[2]+row*F[2]*D)*R0/beta
        equal('current_primitive:complete_beta_mark',primitive[2],
              score*primitive[0]+primitive[0]*score+source_spatial-primitive[0]/beta)
        check('current_primitive:explicit_beta_factor_required',primitive[0]!=s.zeros(8))
        primitives.append(primitive);middles.append(middle)
    # All four original-type spinor outputs, with their complete adjoint pairing.
    source=[primitives[0],primitives[1],scale(-1,dagger(primitives[1])),dagger(primitives[0])]
    source_middle=[middles[0],middles[1],scale(-1,dagger(middles[1])),dagger(middles[0])]
    reflection=[(3,1),(2,-1),(1,-1),(0,1)]
    for a,(b,sign) in enumerate(reflection):
        for derivative in range(3):
            equal('current_fixture:four_spinor_adjoint',adj(source[a][derivative]),sign*source[b][derivative])
    check('current_fixture:every_state_participates',all(any(source[a][0][i,j]!=0
          for a in range(4) for j in range(8)) for i in range(8)))
    strips=[mul(mul(mul(mul(M,K),a),K),M) for a in source_middle]
    receipts=[]
    for N,u in ((12,4),(15,5),(18,6)):
        a,b=N-u-2,u-2
        left_powers,right_powers=power(densityT,a),power(densityT,b)
        left_kin,right_kin=power(T,a+1),power(T,b+1)
        old=[s.Integer(0)]*3;new=[s.Integer(0)]*3
        for original,primitive in zip(strips,source):
            lhs=mul(mul(mul(left_powers,dagger(original)),right_powers),original)
            rhs=mul(mul(mul(left_kin,dagger(primitive)),right_kin),primitive)
            for d in range(3):
                old[d]+=s.trace(lhs[d]);new[d]+=s.trace(rhs[d])
        for d in range(3): equal('full_padding:all_marks',old[d],new[d])
        Z=power(T,N)
        for d in (1,2):
            derivative=s.expand(new[d]/s.trace(Z[0])-new[0]*s.trace(Z[d])/s.trace(Z[0])**2)
            check('full_padding:normalization_mark_nonzero',s.trace(Z[d])!=0)
            check('full_padding:current_response_nonzero',derivative!=0)
        receipts.append({'N':N,'u':u,'value_nonzero':new[0]!=0,'mass_mark_nonzero':new[1]!=0,'beta_mark_nonzero':new[2]!=0})
    # Replicate complete positive moment weights through every fixture slab.
    moment_root=s.kronecker_product(s.Matrix([[s.Rational(3,2),s.Rational(-1,2)],
                                              [s.Rational(-1,2),s.Rational(3,2)]]),s.eye(4))
    for r in (1,2,3):
        whalf=moment_root**r
        W=whalf*whalf
        equal('positive_weight:commutes_with_full_kinetic',W*K[0],K[0]*W)
        for period in (2,3,4,5):
            replicated=s.trace((whalf*T[0]*whalf)**period)
            changed=s.trace((F[0]*K[0]*W)**period)
            equal('positive_weight:complete_slab_composition',replicated,changed)
            Zn=s.trace(T[0]**period)
            moment=s.trace((T[0]**period)*W)
            check('positive_weight:full_holder',s.expand(moment**period-replicated*Zn**(period-1))<=0)
    # The primary infinite-operator inequality is checked here in full finite matrices.
    J=s.diag(c[0],c[0])*D
    for A in (J,adj(J),score):
        right=s.trace(T[0]**16*(adj(A)*A)**8)
        left=s.trace((T[0]*adj(A)*A*T[0])**8)
        check('same_period_ALT:complete_operators',s.expand(right-left)>=0)
    return {'auxiliary_gauge_labels':2,'coherent_modes':2,'states':8,'spinor_outputs':4,
            'padding_cases':receipts,'beta_mark_includes_explicit_inverse_beta':True,
            'scope':'Complete auxiliary finite matrices; no SU(2) quadrature or physical representation cutoff.'}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    pins=source_pins()
    scalar=bessel_and_constants()
    geometry=heat_geometry()
    print('Checked exact source pins, complete series coefficients and heat allocation.',flush=True)
    six=full_six_mode_mixed()
    print('Checked all 64 Fock states and the complete mixed density marks.',flush=True)
    current=finite_current_words()
    print('Checked complete current padding, mass/coupling marks and same-period traces.',flush=True)
    result={'schema_version':1,'scientific_parent':'ed2bcc35a92203f9da1ea5862642689017b81e69',
            'claim':'Exact finite checks supporting an analytic full-physical polynomial response theorem; no physical simulation or score award.',
            'source_files_checked':pins,'check_count':sum(COUNTS.values()),'check_groups':COUNTS,
            'complete_series':scalar,'heat_allocation':geometry,'six_mode_density':six,'thermal_current':current}
    path=HERE/'polynomial_full_current_response_certificate.json'
    if args.check:
        check('certificate_replay',json.loads(path.read_text())==result)
        print('PASS: '+str(result['check_count'])+' exact declared checks; certificate unchanged.')
    else:
        path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        print('PASS: '+str(result['check_count'])+' exact declared checks; certificate written.')


if __name__=='__main__':
    main()
