#!/usr/bin/env python3
"""Exact finite symbolic controls, not a test of the D06 continuum bound.
A true 4-spin Wilson temporal hopping block: each chirality has three adjoint
colors and two spins, on two sites. C pairs opposite chiralities. In a
charge-compatible affine variation the positive zero-hop orientation gives
Pf(CD)=det(D_minus)^2. With two opposite (possibly AP) forward links this is
[det(A^2 I - s R(q) W)]^2, including both reverse projectors in D_plus.
Check actual raw Pfaffian derivatives, Haar polynomial moments, Euler contact.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod
import sympy as S

x = S.symbols('w x y z')
w,u,v,z = x
P = lambda a: S.Poly(a, *x, domain=S.QQ)
zero = P(0)
one = P(1)

# Unit-quaternion adjoint on the whole homogeneous coordinate polynomial.
R = [list(map(P,row)) for row in (
 (w*w+u*u-v*v-z*z, 2*(u*v-w*z), 2*(u*z+w*v)),
 (2*(u*v+w*z), w*w-u*u+v*v-z*z, 2*(v*z-w*u)),
 (2*(u*z-w*v), 2*(v*z+w*u), w*w-u*u-v*v+z*z))]
L = [((0,0,0),(0,0,-1),(0,1,0)),
     ((0,0,1),(0,0,0),(-1,0,0)),
     ((0,-1,0),(1,0,0),(0,0,0))]
# q'=(0,e_j/2)q: true invariant generator, all signs fixed by quaternion multiplication.
vel = [(-u/2,w/2,-z/2,v/2),(-v/2,z/2,w/2,-u/2),(-z/2,-v/2,u/2,w/2)]
vel = [list(map(P, a)) for a in vel]

def xi(j,f):
    return sum((f.diff(a)*b for a,b in zip(x,vel[j])), zero)

def mm(A,B):
    return [[sum((A[i][j]*B[j][k] for j in range(3)),zero) for k in range(3)] for i in range(3)]

def eval_mat(M,point):
    sub = dict(zip(x,point))
    return S.Matrix([[a.as_expr().subs(sub) for a in row] for row in M])

KR=[mm(a,R) for a in L]
cas=0
for i,j in product(range(3),repeat=2):
    for k in range(3):
        assert xi(k,R[i][j]) == KR[k][i][j]
        cas+=1
    assert sum((xi(k,xi(k,R[i][j])) for k in range(3)),zero) == -2*R[i][j]
    cas+=1

perms=[(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))) for p in permutations(range(3))]

def det_coeff(M,N):
    d=[zero]*4
    for p,sgn in perms:
        for mask in range(8):
            a=one*sgn
            for i in range(3):
                a *= (N if mask>>i&1 else M)[i][p[i]]
            d[mask.bit_count()]+=a
    return d

def rawjets(M,N):
    d0,d1,d2,_=det_coeff(M,N)
    # raw derivative of a squared determinant, not squared first log derivative
    return d0*d0, 2*d0*d1, 2*d1*d1+4*d0*d2

def haar(f):
    a=Q()
    for ms,c in f.terms():
        if any(k%2 for k in ms): continue
        n=sum(ms)//2
        top=prod(prod(range(1,k,2)) for k in ms)
        bottom=prod(range(4,4+2*n,2))
        a += Q(int(c.p),int(c.q))*Q(top,bottom)
    return a

# Fixed noncentral second link; rational point on S^3.
second = tuple(map(S.Rational, (S.Rational(3,5),0,S.Rational(4,5),0)))
W = eval_mat(R,second)
Wpoly=[[P(W[i,j]) for j in range(3)] for i in range(3)]
RW=mm(R,Wpoly)
kw=[mm(K,Wpoly) for K in KR]

ward=0; raw=0; local=0; missing_quartic_witness=0; missing_contact_witness=0; nonzero_vac=0
for A,sgn in product((S.Rational(3),S.Rational(9,2)),(-1,1)):
    M=[[P((A*A if i==j else 0))-sgn*RW[i][j] for j in range(3)] for i in range(3)]
    N=[[sgn*RW[i][j] for j in range(3)] for i in range(3)]
    vac,b,_=rawjets(M,N)
    nonzero_vac += haar(vac)!=0
    js=[]; rs=[]
    for k in range(3):
        jmat=[[sgn*kw[k][i][j] for j in range(3)] for i in range(3)]
        vac2,j,r=rawjets(M,jmat)
        assert vac2==vac and xi(k,vac)==-j
        raw+=1;js.append(j);rs.append(r)
    assert sum((xi(k,js[k]) for k in range(3)),zero)==-2*b-sum(rs,zero)
    raw+=1
    assert not sum(rs,zero).is_zero
    # Wilson single-link weight is exp(beta F), with frozen real quaternion staple F.
    for F in map(P, (w,2*w+u-v+S.Rational(3,4)*z)):
        # Gauge-independent and overlapping gauge spectators. Keep the latter derivative contact.
        for O in map(P,(1,1+u+2*v*z,w*u+z*z)):
            force0=sum(rs,zero)
            force1=-sum((js[k]*xi(k,F) for k in range(3)),zero)
            rhs=sum((js[k]*xi(k,O) for k in range(3)),zero)
            for n in range(5):
                f0=F**n * S.Rational(1,factorial(n))
                f1=(F**(n-1))*S.Rational(1,factorial(n-1)) if n else zero
                assert haar((2*b+force0)*O*f0 + force1*O*f1 - rhs*f0)==0
                ward+=1
                if haar(2*b*O*f0+force1*O*f1-rhs*f0)!=0: missing_quartic_witness+=1
                if haar((2*b+force0)*O*f0+force1*O*f1)!=0: missing_contact_witness+=1
            for k in range(3):
                # Independent invariant derivative identity under Haar, polynomial only.
                g=js[k]*O*(F**2)
                assert haar(xi(k,g))==0
                local+=1
assert missing_quartic_witness and missing_contact_witness and nonzero_vac==4

# Full site scaling: 12 Four-spin Majorana variables, equivalently six coherent
# row and column variables. This test uses the 6x6 chirality block of the same
# charge-compatible D and det(D_minus)^2, including both other-site contacts.
tau,sigma=S.symbols('tau sigma')
Is=S.eye(3); Z=S.zeros(3); P0=S.diag(1,1,1,0,0,0);P1=S.eye(6)-P0
scaling=0
for qpoint,sgn in product(((1,0,0,0),(S.Rational(3,5),S.Rational(4,5),0,0),(0,0,1,0)),(-1,1)):
    rr=eval_mat(R,qpoint); A=S.Rational(3)
    D=(A*Is).row_join(-rr).col_join((-sgn*W).row_join(A*Is))
    L0=(P0*D+D*P0)/2
    # determinant uses both spin copies in the Majorana Pfaffian orientation;
    # calculate independent affine t,s jets by expanding determinant exactly.
    vac = D.det()**2
    poly0=S.Poly((D+tau*L0).det(method='domain-ge')**2,tau)
    assert poly0.nth(1)==6*vac
    scaling+=1
    for Psrc,deg in ((P0,2),(P1,0)):
        p=S.Poly((D+tau*L0+sigma*Psrc).det(method='domain-ge')**2,tau,sigma)
        first=p.coeff_monomial(sigma)
        mixed=p.coeff_monomial(tau*sigma)
        assert mixed==(6-S.Rational(deg,2))*first
        scaling+=1

# Separated original padded norm: all finite weights strictly positive and any
# one nonzero entry forces positive norm; source centering survives padding.
thermal=0
for lambdas, N, t, width in product(((Q(1),Q(2,3),Q(1,7)),(Q(2),Q(1),Q(1,9))),(20,30),(8,10),(3,5)):
    if not (t>width and N-t>width): continue
    ztherm=sum(a**N for a in lambdas)
    weights=[[a**(N-t-width)*b**(t-width)/ztherm for b in lambdas] for a in lambdas]
    for i,j in product(range(3),repeat=2):
        assert weights[i][j]>0
        for xval in (Q(-3,7),Q(),Q(4,9)):
            assert (weights[i][j]*xval*xval==0)==(xval==0)
            thermal+=1
print(f'PASS: {cas} adjoint Casimir, {raw} raw polynomial jets, {ward} Haar Ward beta coefficients, {local} Haar derivative controls; {missing_quartic_witness} nonzero omitted-quartic and {missing_contact_witness} omitted-contact witnesses; {scaling} native site-scaling jets; {thermal} padded transfer null checks.')
