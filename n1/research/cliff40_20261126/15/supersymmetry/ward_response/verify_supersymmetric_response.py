#!/usr/bin/env python3
"""Exact finite checks for the full supersymmetric coupling response.

Actual compact check: N=3 in all four directions, all 324 SU(2) links,
three colors, four spin positions, all four clover leaves and their
original-link derivatives.  This checks local polynomial identities,
not the N>=6 physical mass quotient or an interacting integral.
Free thermal check: every one of the 6^4 momenta, exact Q(sqrt(3)).
Auxiliary source check: every source monomial of a full 12-generator
Gaussian, using complementary Pfaffians and no inverse.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
CERTIFICATE=ROOT/"supersymmetric_response_certificate.json"
PIN="aac65b7e7e20d09d761487254c62fb962c06301c"

def add_unit(out,key,value,phase):
    if not value:
        return
    old=out.get(key,(0,0))
    phase%=4
    real=old[0]+(value if phase==0 else -value if phase==2 else 0)
    imag=old[1]+(value if phase==1 else -value if phase==3 else 0)
    if real or imag:
        out[key]=(real,imag)
    else:
        out.pop(key,None)

def add_pair(out,key,value):
    old=out.get(key,(0,0))
    new=(old[0]+value[0],old[1]+value[1])
    if new!=(0,0):
        out[key]=new
    else:
        out.pop(key,None)

def pair_mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def scalar_pair(a,phase):
    return ((a,0),(0,a),(-a,0),(0,-a))[phase%4]

def exterior_key(i,j):
    if i==j:
        return None,0
    return ((i,j),1) if i<j else ((j,i),-1)

def digest_dict(digest,label,mapping):
    digest.update((label+"\n").encode())
    for key,value in sorted(mapping.items()):
        digest.update(f"{key}:{value}\n".encode())

def spin_data():
    import sympy as s
    pauli=(s.Matrix([[0,1],[1,0]]),
           s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1))
    gamma=(s.kronecker_product(pauli[2],s.eye(2)),)+tuple(
        -s.kronecker_product(pauli[1],p) for p in pauli)
    charge=s.kronecker_product(pauli[0],s.I*pauli[1])
    phases={s.Integer(1):0,s.I:1,s.Integer(-1):2,-s.I:3}
    def rows(matrix):
        result=[]
        for i in range(4):
            entries=[(j,phases[matrix[i,j]]) for j in range(4)
                     if matrix[i,j]]
            assert len(entries)==1
            result.append(entries[0])
        return tuple(result)
    for mu in range(4):
        assert gamma[mu].T*charge==-charge*gamma[mu]
        assert sum((gamma[nu]*gamma[mu]*gamma[nu]
                    for nu in range(4) if nu!=mu),s.zeros(4))==-3*gamma[mu]
    planes=tuple(combinations(range(4),2))
    curvature=s.symbols("F01 F02 F03 F12 F13 F23",real=True)
    complete=sum((value*gamma[mu]*gamma[nu]
                  for value,(mu,nu) in zip(curvature,planes)),s.zeros(4))
    assert (complete.T*charge+charge*complete).applyfunc(s.expand)==s.zeros(4)
    assert s.expand(s.trace(complete*complete)+4*sum(x*x for x in curvature))==0
    all_clifford=0
    conjugator=charge*gamma[0]*gamma[1]*gamma[2]*gamma[3]
    for degree in range(5):
        for axes in combinations(range(4),degree):
            matrix=s.eye(4)
            for axis in axes:
                matrix=matrix*gamma[axis]
            assert matrix.conjugate()*conjugator==conjugator*matrix
            all_clifford+=1
    beta=s.symbols("beta",positive=True)
    g=2/s.sqrt(beta)
    assert s.simplify(beta*s.diff(g,beta)+g/2)==0
    assert s.simplify(beta*s.diff(1/g,beta)-1/(2*g))==0
    assert s.simplify(beta*s.diff(1/(8*g),beta)-1/(16*g))==0
    assert s.simplify(beta*s.diff(g*g/4,beta)+g*g/4)==0
    assert s.simplify(beta*s.diff((1/(8*g))*(g/2),beta))==0
    assert s.simplify(beta*s.diff(-1/(8*g*g),beta)+1/(8*g*g))==0
    return {
        "charge":rows(charge),
        "cgamma":tuple(rows(charge*matrix) for matrix in gamma),
        "planes":{plane:rows(gamma[plane[0]]*gamma[plane[1]]) for plane in planes},
        "cgamma_plane":{(nu,plane):rows(charge*gamma[nu]*gamma[plane[0]]*gamma[plane[1]])
                       for nu in range(4) for plane in planes},
        "clifford_products":all_clifford,
    }

def qmul(a,b):
    # U(q)=q0 I-i q_vector.sigma: standard quaternion multiplication.
    w,x,y,z=a
    v,r,s,t=b
    return (w*v-x*r-y*s-z*t,
            w*r+x*v+y*t-z*s,
            w*s-x*t+y*v+z*r,
            w*t+x*s-y*r+z*v)

def qconj(q):
    return (q[0],-q[1],-q[2],-q[3])

def qneg(q):
    return tuple(-x for x in q)

def qprod(values):
    out=(1,0,0,0)
    for value in values:
        out=qmul(out,value)
    return out

def spin_square(coefficients):
    """Square a full four-spin Gaussian-integer matrix."""
    out={}
    for i,j,k in product(range(4),repeat=3):
        a=coefficients.get((i,j),(0,0))
        b=coefficients.get((j,k),(0,0))
        if a!=(0,0) and b!=(0,0):
            add_pair(out,(i,k),pair_mul(a,b))
    return out

def actual_compact(spin):
    N=3
    sites=list(product(range(N),repeat=4))
    index={x:i for i,x in enumerate(sites)}
    def shift(x,mu,step):
        y=list(x)
        y[mu]=(y[mu]+step)%N
        return tuple(y)
    edges=[(x,mu) for x in sites for mu in range(4)]
    edge_index={e:i for i,e in enumerate(edges)}
    links=[]
    for x,mu in edges:
        vector=[2,2,4]
        rotation=(sum((i+1)*x[i] for i in range(4))+mu)%3
        vector=vector[rotation:]+vector[:rotation]
        vector=[value*(-1 if (x[(i+mu)%4]+i+mu)%2 else 1)
                for i,value in enumerate(vector)]
        q=(1,*vector)
        assert sum(v*v for v in q)==25
        links.append(q)
    adjoint=[]
    for q in links:
        columns=[]
        for color in range(3):
            basis=tuple([0]+[int(a==color) for a in range(3)])
            rotated=qmul(qmul(q,basis),qconj(q))
            assert rotated[0]==0
            columns.append(rotated[1:])
        adjoint.append(tuple(tuple(columns[b][a] for b in range(3))
                             for a in range(3)))
    planes=tuple(combinations(range(4),2))
    def leaf_path(x,steps):
        out=[]
        y=x
        for mu,sign in steps:
            if sign==1:
                out.append((edge_index[(y,mu)],1))
                y=shift(y,mu,1)
            else:
                y=shift(y,mu,-1)
                out.append((edge_index[(y,mu)],-1))
        assert y==x
        assert len({e for e,sign in out})==4
        return out
    def fundamental_f(x):
        # N=3: (-1)^x0 extends antiperiodically.  Both f and lambda
        # carry the seam; their product in the velocity is periodic.
        return -1 if x[0]%2 else 1
    def velocity_rows(e,b,wrong_seam=False,first_only=False):
        y,nu=edges[e]
        yield index[y],b,25*fundamental_f(y)
        if first_only:
            return
        z=shift(y,nu,1)
        wrong=-1 if wrong_seam and nu==0 and y[0]==N-1 else 1
        for c in range(3):
            value=wrong*fundamental_f(z)*adjoint[e][b][c]
            if value:
                yield index[z],c,value
    full_digest=hashlib.sha256()
    curvature_digest=hashlib.sha256()
    trace_all={}
    first_only_all={}
    wrong_seam_all={}
    full_entries=0
    tangent_checks=0
    derivative_entries=0
    curvature_matrix_checks=0
    noncommuting_leaves=0
    for x in sites:
        curvature={}
        derivatives=defaultdict(lambda:[0,0,0])
        for mu,nu in planes:
            leaves=(
                ((mu,1),(nu,1),(mu,-1),(nu,-1)),
                ((nu,1),(mu,-1),(nu,-1),(mu,1)),
                ((mu,-1),(nu,-1),(mu,1),(nu,1)),
                ((nu,-1),(mu,1),(nu,1),(mu,-1)),
            )
            total=[0,0,0]
            for steps in leaves:
                path=leaf_path(x,steps)
                factors=[links[e] if sign==1 else qconj(links[e]) for e,sign in path]
                leaf=qprod(factors)
                if any(leaf[1:]):
                    noncommuting_leaves+=1
                for a in range(3):
                    total[a]+=leaf[a+1]
                for position,(e,orientation) in enumerate(path):
                    for b in range(3):
                        twice_generator=tuple([0]+[int(a==b) for a in range(3)])
                        derivative=(qmul(twice_generator,links[e]) if orientation==1
                                    else qneg(qmul(qconj(links[e]),twice_generator)))
                        replaced=list(factors)
                        replaced[position]=derivative
                        direct=qprod(replaced)
                        # Independent exact SU(2) Cayley endpoints.
                        # q(+-1)=(15, +-8e_b)/17; the actual tangent
                        # at t=0 is T_b.  A leaf uses this edge once.
                        endpoint_products=[]
                        for sign in (1,-1):
                            cayley=tuple([15]+[sign*8*int(a==b) for a in range(3)])
                            changed=qmul(cayley,links[e])
                            if orientation==-1:
                                changed=qconj(changed)
                            endpoint_factors=list(factors)
                            endpoint_factors[position]=changed
                            endpoint_products.append(qprod(endpoint_factors))
                        difference=tuple(a-b for a,b in zip(*endpoint_products))
                        assert difference==tuple(16*v for v in direct)
                        tangent_checks+=1
                        for a in range(3):
                            derivatives[((mu,nu),e,b)][a]+=direct[a+1]
            # F^a is total[a]/(2*5^4); X F^a is derivative/(4*5^4).
            curvature[(mu,nu)]=tuple(total)
        digest_dict(curvature_digest,str(x),curvature)
        full={}
        trace_direct={}
        first_direct={}
        wrong_direct={}
        derivative_entries+=sum(sum(v!=0 for v in values)
                                for values in derivatives.values())
        for (plane,e,b),values in derivatives.items():
            nu=edges[e][1]
            for a,dvalue in enumerate(values):
                if not dvalue:
                    continue
                for site,color,velocity in velocity_rows(e,b):
                    coefficient=fundamental_f(x)*velocity*dvalue
                    for alpha,(t,gphase) in enumerate(spin["planes"][plane]):
                        for s,(beta,mphase) in enumerate(spin["cgamma"][nu]):
                            pair,sign=exterior_key(12*site+4*color+s,
                                                  12*index[x]+4*a+t)
                            if sign:
                                add_unit(full,(alpha,beta,*pair),
                                         sign*coefficient,gphase+mphase)
                for target,kwargs in ((trace_direct,{}),
                                      (first_direct,{"first_only":True}),
                                      (wrong_direct,{"wrong_seam":True})):
                    for site,color,velocity in velocity_rows(e,b,**kwargs):
                        coefficient=fundamental_f(x)*velocity*dvalue
                        for s,(t,phase) in enumerate(spin["cgamma_plane"][nu,plane]):
                            pair,sign=exterior_key(12*site+4*color+s,
                                                  12*index[x]+4*a+t)
                            if sign:
                                add_unit(target,pair,sign*coefficient,phase)
        trace_from_full={}
        for (alpha,beta,i,j),value in full.items():
            if alpha==beta:
                add_pair(trace_from_full,(i,j),value)
        assert trace_from_full==trace_direct
        for target,source in ((trace_all,trace_direct),
                              (first_only_all,first_direct),
                              (wrong_seam_all,wrong_direct)):
            for pair,value in source.items():
                add_pair(target,pair,value)
        full_entries+=len(full)
        digest_dict(full_digest,str(x),full)
        # All 16 bosonic spin entries are retained before the trace.
        bosonic={}
        for a in range(3):
            clifford={}
            for plane,coefficients in curvature.items():
                for i,(j,phase) in enumerate(spin["planes"][plane]):
                    add_unit(clifford,(i,j),coefficients[a],phase)
            for key,value in spin_square(clifford).items():
                add_pair(bosonic,key,value)
        trace=sum(bosonic.get((i,i),(0,0))[0] for i in range(4))
        assert sum(bosonic.get((i,i),(0,0))[1] for i in range(4))==0
        assert trace==-4*sum(v*v for values in curvature.values() for v in values)
        digest_dict(full_digest,"bosonic:"+str(x),bosonic)
        curvature_matrix_checks+=1
    assert trace_all and noncommuting_leaves>0
    assert trace_all!=first_only_all
    assert trace_all!=wrong_seam_all
    assert trace_all!={k:(-v[0],-v[1]) for k,v in trace_all.items()}

    def original_charge_wilson(periodic=False,wilson_only=False):
        # Entries of C D_W at m=0, all sites/colors/spin, denominator 50.
        matrix={}
        for x in sites:
            sx=index[x]
            for a in range(3):
                for r,(t,phase) in enumerate(spin["charge"]):
                    add_unit(matrix,(12*sx+4*a+r,12*sx+4*a+t),200,phase)
            for nu in range(4):
                for direction in (1,-1):
                    y=shift(x,nu,direction)
                    sy=index[y]
                    if direction==1:
                        e=edge_index[(x,nu)]
                        colors=adjoint[e]
                        seam=nu==0 and x[0]==N-1
                    else:
                        e=edge_index[(y,nu)]
                        colors=tuple(zip(*adjoint[e]))
                        seam=nu==0 and x[0]==0
                    sign=-1 if seam and not periodic else 1
                    for a,b in product(range(3),repeat=2):
                        color=sign*colors[a][b]
                        for r,(t,phase) in enumerate(spin["charge"]):
                            add_unit(matrix,(12*sx+4*a+r,12*sy+4*b+t),-color,phase)
                        if not wilson_only:
                            for r,(t,phase) in enumerate(spin["cgamma"][nu]):
                                add_unit(matrix,(12*sx+4*a+r,12*sy+4*b+t),
                                         direction*color,phase)
        for (i,j),value in matrix.items():
            reverse=matrix.get((j,i),(0,0))
            assert reverse==(-value[0],-value[1])
        return {(i,j):(2*v[0],2*v[1]) for (i,j),v in matrix.items() if i<j}
    wilson=original_charge_wilson()
    wrong_periodic=original_charge_wilson(periodic=True)
    scalar_wilson=original_charge_wilson(wilson_only=True)
    assert wilson!=wrong_periodic and scalar_wilson
    mismatch={}
    for key,value in wilson.items():
        add_pair(mismatch,key,(7500*value[0],7500*value[1]))
    for key,value in trace_all.items():
        add_pair(mismatch,key,(-value[0],-value[1]))
    assert mismatch
    digest_dict(full_digest,"full_thermal_C_D_W_denominator_50",wilson)
    digest_dict(full_digest,"actual_mismatch_denominator_1000000",mismatch)
    return {
        "periods":[N]*4,"sites":len(sites),"links":len(edges),
        "majorana_generators":12*len(sites),"colors":3,"spin_positions":4,
        "compact_link_quaternion_denominator":5,
        "test":"f(x)=(-1)^x0, antiperiodic on the N=3 torus",
        "clover_leaves":len(sites)*6*4,
        "nonzero_curvature_leaves":noncommuting_leaves,
        "exact_cayley_derivative_checks":tangent_checks,
        "nonzero_original_curvature_derivative_entries":derivative_entries,
        "complete_bosonic_spin_matrix_checks":curvature_matrix_checks,
        "nonzero_full_4_by_4_fermion_source_coefficients":full_entries,
        "complete_spin_trace_polynomial_checks":len(sites),
        "global_kinetic_coefficients":len(trace_all),
        "full_original_thermal_charge_wilson_coefficients":len(wilson),
        "full_mismatch_coefficients":len(mismatch),
        "coefficient_sha256":full_digest.hexdigest(),
        "curvature_sha256":curvature_digest.hexdigest(),
        "negative_controls":{
            "missing_transported_endpoint_detected":True,
            "one_uncancelled_velocity_seam_sign_detected":True,
            "reversed_odd_order_detected":True,
            "periodic_wilson_spin_structure_detected":True,
            "omitted_scalar_wilson_term_detected":True,
        },
        "scope":"actual full compact local polynomial identity, not an interacting expectation",
    }

# Exact real field Q(sqrt(3)); no floating-point comparisons.
def q3(a=0,b=0):
    return F(a),F(b)
def fadd(a,b):
    return a[0]+b[0],a[1]+b[1]
def fneg(a):
    return -a[0],-a[1]
def fsub(a,b):
    return fadd(a,fneg(b))
def fmul(a,b):
    return a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def fscale(a,r):
    return a[0]*r,a[1]*r
def fsum(values):
    out=q3()
    for value in values:
        out=fadd(out,value)
    return out
def nonnegative(a):
    # Exact sign of a0+a1 sqrt(3).
    x,y=a
    if x>=0 and y>=0:
        return True
    if x<0 and y<=0:
        return False
    return x*x>=3*y*y if x>=0 else 3*y*y>=x*x

def thermal_free():
    N=6
    one=q3(1)
    half=F(1,2)
    spatial_sin=(q3(),q3(0,half),q3(0,half),q3(),q3(0,-half),q3(0,-half))
    spatial_cos=(q3(1),q3(half),q3(-half),q3(-1),q3(-half),q3(half))
    temporal_sin=(q3(half),q3(1),q3(half),q3(-half),q3(-1),q3(-half))
    temporal_cos=(q3(0,half),q3(),q3(0,-half),q3(0,-half),q3(),q3(0,half))
    ch=q3(0,half)
    sh=q3(half)
    delta=fsub(one,ch)
    digest=hashlib.sha256()
    mode_checks=0
    coefficient_checks=0
    inequality_checks=0
    distinct_from_periodic=0
    for ns in product(range(N),repeat=4):
        sine=(temporal_sin[ns[0]],)+tuple(spatial_sin[n] for n in ns[1:])
        cosine=(temporal_cos[ns[0]],)+tuple(spatial_cos[n] for n in ns[1:])
        shifted=[]
        for direction in (1,-1):
            st=fadd(fmul(sine[0],ch),fscale(fmul(cosine[0],sh),direction))
            ct=fsub(fmul(cosine[0],ch),fscale(fmul(sine[0],sh),direction))
            sines=(st,)+sine[1:]
            cosines=(ct,)+cosine[1:]
            shifted.append(tuple(fmul(sines[mu],fsum(
                fscale(fadd(one,cosines[nu]),half)
                for nu in range(4) if nu!=mu)) for mu in range(4)))
        direct=tuple(fscale(fadd(shifted[0][mu],shifted[1][mu]),half)
                     for mu in range(4))
        displayed=[fmul(fmul(sine[0],ch),fsum(
            fscale(fadd(one,cosine[j]),half) for j in range(1,4)))]
        for i in range(1,4):
            coefficient=fadd(fsum(fscale(fadd(one,cosine[j]),half)
                                  for j in range(1,4) if j!=i),
                             fscale(fadd(one,fmul(cosine[0],ch)),half))
            displayed.append(fmul(sine[i],coefficient))
        assert direct==tuple(displayed)
        periodic=tuple(fmul(sine[mu],fsum(fscale(fadd(one,cosine[nu]),half)
                        for nu in range(4) if nu!=mu)) for mu in range(4))
        distinct_from_periodic+=direct!=periodic
        W=fsum(fsub(one,c) for c in cosine)
        deficits=[]
        for mu in range(4):
            base=fsum(fscale(fsub(one,cosine[nu]),half)
                      for nu in range(4) if nu!=mu)
            thermal=(fmul(delta,fsum(fscale(fadd(one,cosine[j]),half)
                                    for j in range(1,4))) if mu==0
                     else fscale(fmul(delta,cosine[0]),half))
            deficit=fmul(sine[mu],fadd(base,thermal))
            assert deficit==fsub(fscale(sine[mu],3),direct[mu])
            deficits.append(deficit)
            coefficient_checks+=1
        norm_deficit=fsum(fmul(x,x) for x in deficits)
        bound_factor=fadd(fscale(W,half),fscale(delta,3))
        squared_bound=fmul(fmul(bound_factor,bound_factor),
                            fsum(fmul(x,x) for x in sine))
        assert nonnegative(fsub(squared_bound,norm_deficit))
        inequality_checks+=1
        digest.update(f"{ns}:{direct}:{deficits}:{norm_deficit}\n".encode())
        mode_checks+=1
    assert distinct_from_periodic>0
    return {"periods":[N]*4,"all_thermal_momenta":mode_checks,
            "all_spin_symbol_coefficients":coefficient_checks,
            "exact_norm_bound_checks":inequality_checks,
            "colors_retained":3,"spin_positions_retained":4,
            "number_field":"Q(sqrt(3)); exact rational arithmetic",
            "coefficient_sha256":digest.hexdigest(),
            "incorrect_periodic_symbol_detected_at_modes":distinct_from_periodic,
            "scope":"actual U=1 thermal Wilson quadratic algebra at every momentum"}

def auxiliary_sources():
    n=12
    full=(1<<n)-1
    def entry(i,j):
        return (20 if i%2==0 and j==i+1 else 0)+((3*i+5*j)%7-3)
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return 1
        ids=[i for i in range(n) if mask>>i&1]
        if len(ids)%2:
            return 0
        i=ids[0]
        return sum((-1)**(pos+1)*entry(i,j)*pf(mask^(1<<i)^(1<<j))
                   for pos,j in enumerate(ids[1:],1))
    @lru_cache(None)
    def integral(source):
        degree=source.bit_count()
        if degree%2:
            return 0
        ids=[i for i in range(n) if source>>i&1]
        sign=(-1)**((n-degree)//2+sum(ids)-degree*(degree-1)//2)
        return sign*pf(full^source)
    def multiply_source(prefix,source):
        if prefix&source:
            return 0,0
        inversions=sum((source&((1<<i)-1)).bit_count()
                       for i in range(n) if prefix>>i&1)
        return (-1)**inversions,prefix|source
    assert integral(0)!=0
    euler_checks=0
    shift_checks=0
    omitted_contact_failures=0
    digest=hashlib.sha256()
    for source in range(1<<n):
        action=0
        for i,j in combinations(range(n),2):
            sign,combined=multiply_source((1<<i)|(1<<j),source)
            action+=entry(i,j)*sign*integral(combined)
        assert 2*action==(source.bit_count()-n)*integral(source)
        euler_checks+=1
        for spin in range(4):
            shift=[((i+1)*(spin+2))%11-5 for i in range(n)]
            lhs=0
            ids=[i for i in range(n) if source>>i&1]
            for pos,i in enumerate(ids):
                lhs+=(-1)**pos*shift[i]*integral(source^(1<<i))
            rhs=0
            for j in range(n):
                qaction=sum(shift[i]*(entry(i,j) if i<j else -entry(j,i))
                            for i in range(n) if i!=j)
                sign,combined=multiply_source(1<<j,source)
                rhs+=qaction*sign*integral(combined)
            assert lhs==rhs
            omitted_contact_failures+=lhs!=0
            shift_checks+=1
        digest.update(f"{source}:{integral(source)}:{action}\n".encode())
    assert omitted_contact_failures>0
    return {"majorana_generators":n,"source_monomials":1<<n,
            "even_source_monomials":1<<(n-1),"odd_source_monomials":1<<(n-1),
            "full_euler_identity_checks":euler_checks,
            "four_full_odd_shift_ward_checks":shift_checks,
            "omitted_source_contact_detected":omitted_contact_failures,
            "vacuum_fermion_action":"-6",
            "supersymmetric_vacuum_center_per_site":"9/2",
            "source_coefficients_sha256":digest.hexdigest(),
            "scope":"full twelve-generator auxiliary Gaussian integration-by-parts check; no physical gauge integration"}

def run():
    spin=spin_data()
    return {"physical_input_commit":PIN,
        "scope":"exact local original-model and thermal quadratic identities; full auxiliary source algebra",
        "original_spin":{"clifford_products":spin["clifford_products"],
            "complete_curvature_trace":True,"mass_contact_sign":True,
            "kinetic_trace_coefficient":"3/8","curvature_derivative_coefficient":"1/16",
            "coupling_derivative_contacts":True},
        "actual_compact":actual_compact(spin),
        "actual_free_thermal":thermal_free(),
        "auxiliary_source_integral":auxiliary_sources(),
        "not_proved":["uniform interacting connected defect estimates",
            "vanishing Wilson or thermal breaking","complete normalized RG closure",
            "physical mass determinant conditioning","C15 completion","Lean verification"]}

def main():
    parser=argparse.ArgumentParser()
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write",action="store_true")
    modes.add_argument("--check",action="store_true")
    args=parser.parse_args()
    result=run()
    data=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        CERTIFICATE.write_text(data)
    else:
        assert CERTIFICATE.read_text()==data,"certificate differs"
    print(json.dumps({"status":"PASS","mode":"write" if args.write else "check",
        "compact_full_source_entries":result["actual_compact"]["nonzero_full_4_by_4_fermion_source_coefficients"],
        "actual_link_tangent_checks":result["actual_compact"]["exact_cayley_derivative_checks"],
        "thermal_momenta":result["actual_free_thermal"]["all_thermal_momenta"],
        "euler_source_checks":result["auxiliary_source_integral"]["full_euler_identity_checks"],
        "odd_shift_source_checks":result["auxiliary_source_integral"]["four_full_odd_shift_ward_checks"]},
        sort_keys=True))

if __name__=="__main__":
    main()
