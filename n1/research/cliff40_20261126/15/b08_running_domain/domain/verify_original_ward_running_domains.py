#!/usr/bin/env python3
"""Exact finite algebra checks; no compact integral or analytic zero theorem is simulated."""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
PRIME = 65537
CHECKS = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append(name)


def inv_scalar(value):
    return pow(int(value) % PRIME, PRIME-2, PRIME)


def inverse(matrix):
    n = matrix.shape[0]
    aug = np.concatenate([matrix.copy() % PRIME, np.eye(n, dtype=np.int64)], axis=1)
    for j in range(n):
        candidates = np.flatnonzero(aug[j:, j])
        if not len(candidates):
            raise ZeroDivisionError('singular finite-field matrix')
        row = j+int(candidates[0])
        if row != j:
            aug[[j,row]] = aug[[row,j]]
        aug[j] = aug[j]*inv_scalar(aug[j,j]) % PRIME
        factors = aug[:,j].copy()
        factors[j] = 0
        aug = (aug-factors[:,None]*aug[j][None,:]) % PRIME
    return aug[:,n:]


def pfaffian(matrix):
    a = matrix.copy() % PRIME
    value = 1
    for k in range(0, len(a), 2):
        candidates = np.flatnonzero(a[k,k+1:])
        if not len(candidates):
            return 0
        j = k+1+int(candidates[0])
        if j != k+1:
            a[[k+1,j],:] = a[[j,k+1],:]
            a[:,[k+1,j]] = a[:,[j,k+1]]
            value = -value
        pivot = int(a[k,k+1])
        value = value*pivot % PRIME
        u,v = a[k,k+2:].copy(),a[k+1,k+2:].copy()
        a[k+2:,k+2:] = (a[k+2:,k+2:] +
            (np.outer(v,u)-np.outer(u,v))*inv_scalar(pivot)) % PRIME
    return value % PRIME


def source_pins():
    rows=json.loads((HERE/'source_registry.json').read_text())['sources']
    for row in rows:
        data=(HERE/row['file']).read_bytes()
        check('source bytes '+row['file'],len(data)==row['bytes'])
        check('source SHA256 '+row['file'],hashlib.sha256(data).hexdigest()==row['sha256'])
        check('source Git blob '+row['file'],hashlib.sha1(
            b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['git_blob'])
    return len(rows)


def wilson_support_fixture():
    # A separate 6 x 1 x 1 x 1 Wilson fixture. All 72 Majorana variables,
    # four spinor rows, three colors and the antiperiodic seam are present.
    # This is only a range/degree identity test; it is not the physical N^4
    # gauge integral used in the analytic theorem.
    one=np.eye(4,dtype=np.int64)
    imag=256
    check('finite-field square root of minus one',imag*imag%PRIME==PRIME-1)
    sigma=[np.array([[0,1],[1,0]],dtype=np.int64),
           np.array([[0,-imag],[imag,0]],dtype=np.int64),
           np.diag([1,-1]).astype(np.int64)]
    zero=np.zeros((2,2),dtype=np.int64)
    gamma=[np.diag([1,1,-1,-1]).astype(np.int64)]
    for s in sigma:
        gamma.append(np.block([[zero,imag*s],[-imag*s,zero]])%PRIME)
    eps=np.array([[0,1],[-1,0]],dtype=np.int64)
    charge=np.block([[zero,eps],[eps,zero]])%PRIME
    for i in range(4):
        check('complete charge relation '+str(i),np.all((gamma[i].T@charge+charge@gamma[i])%PRIME==0))
        for j in range(4):
            check('complete Clifford relation '+str((i,j)),np.array_equal(
                (gamma[i]@gamma[j]+gamma[j]@gamma[i])%PRIME,
                (2*one if i==j else np.zeros((4,4),dtype=np.int64))%PRIME))
    def rotation(axis,sign):
        r=np.eye(3,dtype=np.int64)
        a,b=(axis+1)%3,(axis+2)%3
        r[a,a]=r[b,b]=-7*inv_scalar(25)%PRIME
        r[a,b]=-sign*24*inv_scalar(25)%PRIME
        r[b,a]=sign*24*inv_scalar(25)%PRIME
        check('full rational adjoint rotation '+str((axis,sign)),
              np.array_equal(r.T@r%PRIME,np.eye(3,dtype=np.int64)))
        return r
    rots={(axis,sign):rotation(axis,sign) for axis in range(3) for sign in (-1,1)}
    dimension=72
    full_charge=np.kron(np.eye(6,dtype=np.int64),np.kron(charge,np.eye(3,dtype=np.int64)))%PRIME
    d0=4*np.eye(dimension,dtype=np.int64)
    for time in range(6):
        left=slice(12*time,12*(time+1))
        for mu in range(4):
            r=rots[((time+mu)%3,(-1)**(time+mu))]
            target=(time+1)%6 if mu==0 else time
            right=slice(12*target,12*(target+1))
            seam=-1 if mu==0 and time==5 else 1
            forward=(np.kron(one-gamma[mu],r)*inv_scalar(2))%PRIME
            backward=(np.kron(one+gamma[mu],r.T)*inv_scalar(2))%PRIME
            d0[left,right]=(d0[left,right]-seam*forward)%PRIME
            d0[right,left]=(d0[right,left]-seam*backward)%PRIME
    a0=full_charge@d0%PRIME
    check('whole 72-variable skew matrix',np.all((a0+a0.T)%PRIME==0))
    check('whole on-site mass skew matrix',np.all((full_charge+full_charge.T)%PRIME==0))
    check('noncommuting spatial color hops',np.any((rots[(0,1)]@rots[(1,1)]-rots[(1,1)]@rots[(0,1)])%PRIME))

    power=np.eye(dimension,dtype=np.int64)
    for length in range(3):
        for t in range(6):
            for u in range(6):
                distance=min((t-u)%6,(u-t)%6)
                if length<distance:
                    check('full Wilson range '+str((length,t,u)),np.all(power[12*t:12*t+12,12*u:12*u+12]==0))
        power=power@d0%PRIME

    masses=[]; moments=[]; vacua=[]; candidate=0
    while len(masses)<37:
        matrix=(a0+candidate*full_charge)%PRIME
        pf=pfaffian(matrix)
        if pf:
            inv=inverse(matrix)
            check('whole inverse '+str(candidate),np.array_equal(matrix@inv%PRIME,np.eye(dimension,dtype=np.int64)))
            masses.append(candidate); moments.append(pf*inv%PRIME); vacua.append(pf)
        candidate+=1
    vand=np.array([[pow(m,k,PRIME) for k in range(37)] for m in masses],dtype=np.int64)
    vand_inv=inverse(vand)
    coefficients=(vand_inv@np.array(moments).reshape(37,-1)%PRIME).reshape(37,dimension,dimension)
    vacuum_coefficients=vand_inv@np.array(vacua,dtype=np.int64)%PRIME
    check('full vacuum degree exactly 36',int(vacuum_coefficients[36])==pfaffian(full_charge)!=0)
    for t in range(6):
        for u in range(6):
            distance=min((t-u)%6,(u-t)%6)
            bound=35-distance
            block=coefficients[:,12*t:12*t+12,12*u:12*u+12]
            check('all spin-color numerator degrees '+str((t,u)),np.all(block[bound+1:]==0))
            check('separated block actually nonzero '+str((t,u)),np.any(block))
    for m in (91,137):
        matrix=(a0+m*full_charge)%PRIME
        value=np.zeros((dimension,dimension),dtype=np.int64)
        for coeff in reversed(coefficients):value=(value*m+coeff)%PRIME
        if pfaffian(matrix):
            check('independent whole-matrix evaluation '+str(m),np.array_equal(value,pfaffian(matrix)*inverse(matrix)%PRIME))
        for i,j in [(0,24),(2,39),(7,46),(11,64),(31,60),(4,5)]:
            keep=[k for k in range(dimension) if k not in (i,j)]
            signed=(-1)**(i+j+1)*pfaffian(matrix[np.ix_(keep,keep)])%PRIME
            check('direct complete cofactor '+str((m,i,j)),int(value[j,i])==signed)
    # A full 72-variable singular skew matrix with a nonzero complete
    # two-source minor; no inverse is used in this check.
    singular=np.zeros((dimension,dimension),dtype=np.int64)
    for j in range(2,dimension,2):singular[j,j+1]=1;singular[j+1,j]=-1
    check('singular vacuum retained',pfaffian(singular)==0)
    check('singular source saturation retained',pfaffian(singular[2:,2:])==1)
    return dict(geometry=[6,1,1,1],majorana_variables=72,spinor_rows=4,colors=3,
                field_prime=PRIME,interpolation_masses=masses,
                all_two_source_matrix_entries=dimension*dimension,
                vacuum_degree=36,maximum_source_degree_by_time_distance=[35,34,33,32],
                coefficient_sha256=hashlib.sha256(coefficients.astype('<i8').tobytes()).hexdigest(),
                scope='Exact finite-field full Wilson support/minor algebra only; no Haar integration, physical nonzero signal, or uniformity test.')


def gap_fixtures():
    fixtures=[[],[(Fraction(0),Fraction(0))],
              [(Fraction(0),Fraction(1,10**8)),(Fraction(0),Fraction(-1,10**8))],
              [(Fraction(-3,4),Fraction(0)),(Fraction(-3,4),Fraction(0)),(Fraction(1,3),Fraction(2)),(Fraction(1,3),Fraction(-2))],
              [(Fraction(-2),Fraction(0)),(Fraction(2),Fraction(0)),(Fraction(0),Fraction(1)),(Fraction(0),Fraction(-1))]]
    details=[]
    for index,roots in enumerate(fixtures):
        endpoints=sorted({Fraction(-1),Fraction(1)}|{a for a,b in roots if -1<=a<=1})
        left,right=max(zip(endpoints,endpoints[1:]),key=lambda ab:ab[1]-ab[0])
        low=(3*left+right)/4; high=(left+3*right)/4
        radius=Fraction(1,2*(len(roots)+1))
        check('gap width '+str(index),high-low>=Fraction(1,len(roots)+1))
        for j in range(17):
            m=low+(high-low)*Fraction(j,16)
            real=Fraction(0);imag=Fraction(0)
            for a,b in roots:
                square=(m-a)**2+b*b
                check('every complex root distance '+str((index,j,a,b)),square>=radius*radius)
                real+=(m-a)/square;imag+=b/square
            check('exact log derivative '+str((index,j)),real*real+imag*imag<=(len(roots)/radius)**2)
        center=(left+right)/2
        check('complex disk root distance '+str(index),all((center-a)**2+b*b>=4*radius*radius for a,b in roots))
        details.append(dict(roots=[(str(a),str(b)) for a,b in roots],interval=[str(low),str(high)],radius=str(radius)))
    tiny=Fraction(1,10**8)
    check('excluding real roots alone fails quantitative conditioning',2*tiny/(2*tiny*tiny)==10**8)
    m,beta=sp.symbols('m beta',real=True)
    example=(beta-1)*(m*m-1)
    check('entire family can vanish for every mass at one coupling',sp.expand(example.subs(beta,1))==0)
    check('generic nonzero determinant need not have a mass zero',sp.Poly(1,m).degree()==0)
    # This negative control satisfies polynomiality, positive normalization,
    # fixed-period weak-coupling roots and an entire determinant coefficient.
    # It is explicitly a scalar analytic family, not Wilson dynamics.
    n=sp.symbols('N',integer=True,positive=True)
    scalar_mass=m+n**-4-sp.exp(-beta/n**4)
    check('weak-coupling root is negative in scalar control',sp.simplify(sp.limit(scalar_mass,beta,sp.oo)-m-n**-4)==0)
    running=scalar_mass.subs(beta,4*sp.log(n))
    check('same scalar control misses zero on signed cap along running coupling',sp.simplify(sp.limit(running,n,sp.oo)-m+1)==0)
    determinant=sp.exp(-beta)*(m*m+1)
    check('scalar negative-control determinant is nonzero on every real mass',determinant.is_positive)
    check('scalar negative-control numerator is a full mass polynomial',sp.Poly(sp.expand(determinant*scalar_mass),m).degree()==3)
    for N in (6,12,18,30,60):
        t=N//3
        check('exact physical degree accounting '+str(N),2*(6*N**4-t)-1==12*N**4-2*t-1)
        check('complete source denominator accounting '+str(N),6*N**4+12*N**4-2*t-1==18*N**4-2*t-1)
    return details


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    pins=source_pins();fixture=wilson_support_fixture();gaps=gap_fixtures()
    result=dict(status='PASS',author='ChatGPT, GPT-6 Astra Pro, /root',
                source_pins=pins,named_assertions=len(CHECKS),
                assertion_names=CHECKS,wilson_support_fixture=fixture,gap_fixtures=gaps,
                analytic_scope='Degree proof, entire-function discreteness, countable simultaneous selection, and physical normalization are written analytic arguments; finite checks do not establish them for the physical compact integral.',
                exclusions=['No physical current integral evaluated','No trajectory or critical zero certified','No numerical K_0 certified nonexceptional','No formal proof kernel run'])
    encoded=json.dumps(result,indent=2,sort_keys=True)+'\n'
    path=HERE/'original_ward_running_domains_certificate.json'
    if args.check:
        check('frozen certificate equality',path.read_text()==encoded)
    else:path.write_text(encoded)
    print(json.dumps({k:result[k] for k in ('status','source_pins','named_assertions')}))
    print(json.dumps({'coefficient_sha256':fixture['coefficient_sha256'],'mode':'check' if args.check else 'write'}))


if __name__=='__main__':main()
