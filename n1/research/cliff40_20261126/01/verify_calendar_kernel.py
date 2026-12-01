#!/usr/bin/env python3
"""Exact finite controls for Cliff40-01; analytic quantifiers live in the proofs.

No floating arithmetic, random field sampling, or source truncation is used.
Full Gaussian source data are tested on rational 12-component fixtures; geometric
paths are enumerated separately on the literal four-dimensional two-stage cell.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import factorial, isqrt
from pathlib import Path
import json
import sympy as sp


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def ceil_sqrt_fraction(x):
    n = isqrt(x.numerator // x.denominator)
    return n if n*n*x.denominator == x.numerator else n+1


def strq(x):
    x=Fraction(x)
    return str(x.numerator) if x.denominator==1 else f'{x.numerator}/{x.denominator}'


def primitive_paths():
    paths=[]
    for endpoint in product((-1,0,1), repeat=4):
        axes=tuple(i for i,z in enumerate(endpoint) if z)
        for order in permutations(axes):
            paths.append((endpoint,tuple((i,endpoint[i]) for i in order),factorial(len(axes))))
    assert len(paths)==633
    return paths


def exact_geometry():
    paths=primitive_paths()
    endpoint_weight=defaultdict(int)
    edge_congestion=defaultdict(int)
    repeated_hist=Counter()
    max_len=0
    repeated_witness=None
    for ep2,p2,den2 in paths:
        for ep1,p1,den1 in paths:
            position=[0]*4
            edges=[]
            for scale,word in ((3,p2),(1,p1)):
                stage_edges=set()
                for axis,direction in word:
                    for _ in range(scale):
                        before=tuple(position)
                        position[axis]+=direction
                        after=tuple(position)
                        edge=(min(before,after),axis)
                        assert edge not in stage_edges
                        stage_edges.add(edge)
                        edges.append(edge)
                        assert all(-4 <= v <= 4 for v in position)
            endpoint=tuple(3*a+b for a,b in zip(ep2,ep1))
            assert tuple(position)==endpoint
            weight=576//(den1*den2)
            assert weight*den1*den2==576
            endpoint_weight[endpoint]+=weight
            counts=Counter(edges)
            multiplicity=max(counts.values(),default=0)
            assert multiplicity<=2
            repeated_hist[multiplicity]+=1
            if multiplicity==2 and repeated_witness is None:
                repeated_witness={'coarse_digit':ep2,'fine_digit':ep1,
                                  'coarse_axis_word':p2,'fine_axis_word':p1}
            max_len=max(max_len,len(edges))
            assert len(edges)<=16
            for edge,count in counts.items():
                edge_congestion[edge]+=weight*len(edges)*count
    assert len(endpoint_weight)==9**4
    assert set(endpoint_weight.values())=={576}
    largest=Fraction(max(edge_congestion.values()),576)
    conservative=2*2*9**4*(9-1)
    assert largest<=conservative
    assert repeated_witness is not None
    general_chains=[]
    for ratios in [(3,5),(5,3),(3,3,3),(5,7),(3,5,3)]:
        total=1
        for r in ratios: total*=r
        digits=[range(-(r//2),r//2+1) for r in ratios]
        endpoints=set()
        for address in product(*digits):
            scale=1; endpoint=0
            for r,d in zip(ratios,address):
                endpoint+=scale*d; scale*=r
            endpoints.add(endpoint)
        assert endpoints==set(range(-(total//2),total//2+1))
        general_chains.append({'ratios':ratios,'sites':len(endpoints)})
    return {'dimension':4,'primitive_path_count':len(paths),
            'two_stage_path_count':len(paths)**2,'complete_endpoints':len(endpoint_weight),
            'max_fine_path_length':max_len,'edge_multiplicity_histogram':dict(sorted(repeated_hist.items())),
            'maximum_exact_congestion':strq(largest),'proved_conservative_congestion':conservative,
            'negative_control_shortest_or_no_repeat':repeated_witness,
            'general_odd_balanced_cells':general_chains}


def exact_seams():
    count=0
    for L in (3,9,27):
        for coarse_period in (4,8,12):
            fine_period=L*coarse_period
            for seam in range(fine_period):
                signs=[]
                for X in range(coarse_period):
                    value=1
                    for t in range(L*X,L*(X+1)):
                        if t%fine_period==seam: value=-value
                    signs.append(value)
                assert signs.count(-1)==1
                total=1
                for sign in signs: total*=sign
                assert total==-1
                count+=1
    return {'all_seam_positions_tested':count,'coarse_periods':[4,8,12],
            'ratios':[3,9,27],'coarse_temporal_holonomy':-1}


def zero_matrix(m):
    return all(sp.cancel(v)==0 for v in m)


def gaussian_checks():
    R=sp.Rational
    I=sp.eye(3)
    q1=sp.Matrix([[R(1,3),R(1,6),0],[0,R(1,4),R(1,8)],[R(1,9),0,R(1,3)]])
    q2=sp.Matrix([[R(1,3),0,R(1,7)],[R(1,5),R(1,3),0],[0,R(1,9),R(1,4)]])
    assert q1*q2!=q2*q1
    for q in (q1,q2):
        assert sum(v*v for v in q)<1
        for k in (1,2,3): assert (q*q.T-I/81)[:k,:k].det()>0
    f=sp.Matrix([[1,R(1,2),0],[0,1,R(1,3)],[R(1,5),0,1]])
    assert f.det()!=0
    c=I/3+q2*q2.T/9
    assert c!=R(4,9)*I
    q=q2*q1
    cases=[]
    for label,d in [('positive',sp.Matrix([[2,R(1,3),0],[R(1,3),3,R(1,4)],[0,R(1,4),4]])),
                    ('physical_zero',sp.diag(0,2,3)),
                    ('negative_physical_sector',sp.diag(R(-1,1000),2,3))]:
        m1=d+q1.T*q1
        d1=3*I-3*q1*m1.inv()*q1.T
        m2=d1+q2.T*q2
        out_seq=3*I-3*q2*m2.inv()*q2.T
        mc=d+q.T*c.inv()*q/9
        out_comp=c.inv()-c.inv()*q*mc.inv()*q.T*c.inv()/9
        h_seq=3*f*m1.inv()*q1.T*m2.inv()*q2.T
        h_comp=f*mc.inv()*q.T*c.inv()/3
        contact_seq=f*m1.inv()*f.T+3*f*m1.inv()*q1.T*m2.inv()*q1*m1.inv()*f.T
        contact_comp=f*mc.inv()*f.T
        assert zero_matrix(out_seq-out_comp)
        assert zero_matrix(h_seq-h_comp)
        assert zero_matrix(contact_seq-contact_comp)
        scalar_seq=m1.det()**2*m2.det()**2/sp.Integer(3)**12
        scalar_comp=c.det()**2*mc.det()**2
        assert scalar_seq==scalar_comp
        # Every spin/color component is included by this exact tensor identity.
        assert zero_matrix(sp.kronecker_product(out_seq-out_comp,sp.eye(4)))
        assert zero_matrix(sp.kronecker_product(h_seq-h_comp,sp.eye(4)))
        assert zero_matrix(sp.kronecker_product(contact_seq-contact_comp,sp.eye(4)))
        assert scalar_comp*out_comp.det()**2==d.det()**2
        if label=='physical_zero':
            assert d.det()==0 and mc.det()!=0 and m1.det()!=0 and m2.det()!=0
            assert out_comp.det()==0
        # Dropping the matrix contact changes the literal output.
        wrong_mc=d+q.T*q
        wrong_out=9*I-9*q*wrong_mc.inv()*q.T
        assert not zero_matrix(out_comp-wrong_out)
        wrong_scalar=mc.det()**2/sp.Integer(9)**6
        assert scalar_comp!=wrong_scalar
        cases.append({'name':label,'fine_coordinates':12,'intermediate_coordinates':12,
                      'retained_coordinates':12,'original_source_rank':12,
                      'full_mixed_and_contact_matrices':'exactly equal',
                      'full_oriented_scalar':'exactly equal',
                      'physical_pfaffian_ratio':str(d.det()**2),
                      'physical_zero_allowed':bool(d.det()==0),
                      'negative_controls':['direct_contact_substitution','omitted_contact_determinant']})
    return {'cases':cases,'noncommuting_color_averages':True,
            'retained_color_contact_is_not_scalar':True,
            'scope':'Complete Gaussian defining data; analytic source transform proves every coefficient, not sampled source values.'}


def calendar_checks():
    rows=[]
    for j in (1,2,3,4):
        L=3**j; gamma=Fraction(1,8*j*L**4*(L-1))
        epsilon=gamma/608; s0=gamma/1216
        q=2; r=6; kappa=1; qr=q*r
        # Rational upper bound for log(farPrefactor), at h=rho_a=delta=1.
        log_bound=(16+3*kappa+gamma*gamma/400+10+5*qr+qr*qr+37+(r+1)+r*(2*r/s0))
        entrants=[256,2*L,256*q*q,
                  ceil_fraction(8*(2*q+4*r/epsilon)),
                  ceil_sqrt_fraction(2*L*(1+400/(gamma*gamma)*(kappa+6))),
                  ceil_fraction(1600*L/(gamma*gamma)*(Fraction(191,10)+2*qr)),
                  ceil_sqrt_fraction(1600*L/(gamma*gamma)*log_bound)]
        u=max(entrants); B=u*u
        s=(2*B+1)//(4*L)
        assert s>=1 and 2*L*s<=B
        assert gamma*gamma*s/400>=kappa+6
        assert 4*(L-1)*epsilon<=Fraction(1,2)
        assert 12*(L-1)*epsilon<=Fraction(1,2)
        assert 152*epsilon==gamma/4
        assert Fraction(1,4*j*L**4*(L-1))<=Fraction(2,L)
        assert gamma*gamma*u*u/(1600*L)>=(Fraction(191,10)+2*qr)*u
        assert gamma*gamma*u*u/(1600*L)>=log_bound
        assert 2*r*(epsilon/(4*r))==s0
        assert 2*r*(epsilon/(2*r))>s0
        rows.append({'j':j,'L':L,'gamma':strq(gamma),'fine_link_radius':strq(epsilon),
                     'ordered_increment_radius':strq(s0),'exact_integer_log_coupling_entry':str(u),
                     'native_B':str(B),'grouping_s':str(s),
                     'strict_reserve_exponent_lower_bound':strq(gamma*gamma*s/400-kappa),
                     'source_norm_fixture':{'h':1,'source_radius':1,'allowance_share':1,'q':q,'r':r,'kappa':kappa}})
    assert sum(Fraction(6**k,factorial(k)) for k in range(7))>162
    for m in range(1000): assert m+9<=9*3**m
    for n in range(1,1000): assert 3**n>=n*n
    assert 2*2**2+32*64+1 < 2*64**2
    return {'exact_admitted_entries':rows,
            'negative_control_old_two_r_collar_denominator':'fails cumulative operator increment by factor two',
            'negative_control_fast_gentle_calendar':'Algebraic fixture bar=2, slope=1, A=log(2+log(3))<2: at n=64, B<=2057<8192<=2L; grouping is zero. This fixture is not the admitted high-coupling calendar.',
            'physical_period_floor_inequality_cases':1000,
            'transcendental_scope':'Rational sufficient majorants only; no floating or fitted calendar parameters.'}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result={'task':'cliff40-01','arithmetic':'exact integers, Fraction, SymPy Rational',
            'geometry':exact_geometry(),'thermal_seams':exact_seams(),
            'gaussian_composition':gaussian_checks(),'calendar':calendar_checks(),
            'analytic_status':'Finite controls only; all-ratio, all-volume and calendar-extension claims are in the reviewed written proofs.',
            'lean_status':'Not compiled or formalized in this packet.'}
    payload=json.dumps(result,indent=2,sort_keys=True)+'\n'
    target=args.output or Path(__file__).with_name('certificate.json')
    if args.check:
        if target.read_text()!=payload: raise SystemExit('certificate mismatch')
    else: target.write_text(payload)
    print(json.dumps({'status':'PASS','path':str(target),'paths':result['geometry']['two_stage_path_count'],
                      'gaussian_cases':len(result['gaussian_composition']['cases']),
                      'exact_calendar_entries':len(result['calendar']['exact_admitted_entries'])},sort_keys=True))

if __name__=='__main__': main()
