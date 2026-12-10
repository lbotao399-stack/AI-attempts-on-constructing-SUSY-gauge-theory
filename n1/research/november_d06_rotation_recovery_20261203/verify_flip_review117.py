#!/usr/bin/env python3
"""Independent exact finite review of R117 canonical flip. Not a hard estimate."""
import sympy as S
from itertools import combinations, product
R=S.Rational
n=5
D=1<<n
r=R(2,7)
I=S.eye(D)
zero=S.zeros(D)
def bitset(k):
    return [i for i in range(n) if k>>i&1]
c=[]
for i in range(n):
    a=S.zeros(D)
    for k in range(D):
        if k>>i&1:
            a[k^(1<<i),k]=(-1)**sum((k>>j)&1 for j in range(i))
    c.append(a)
cd=[a.T for a in c]
def lin(row, ops):
    return sum((z*a for z,a in zip(row,ops) if z),zero)
def add(*polys):
    out={}
    for p in polys:
        for w,k in p.items():
            out[w]=out.get(w,0)+k
    return {w:k for w,k in out.items() if k}
def scale(k,p):
    return {w:k*v for w,v in p.items() if k*v}
def mult(p,q):
    out={}
    for u,a in p.items():
        for v,b in q.items():
            if set(u)&set(v): continue
            sign=(-1)**sum(i>j for i in u for j in v)
            w=tuple(sorted(u+v))
            out[w]=out.get(w,0)+sign*a*b
    return {w:k for w,k in out.items() if k}
def p_lin(row,bar=False):
    return {(i+n if bar else i,):z for i,z in enumerate(row) if z}
def unit(i):
    return {(i,):S.Integer(1)}
def Fpoly(k,B,A):
    # Construct literal Grassmann source before its transfer, ordered from the
    # displayed native spin-block coefficients; no graded superoperator used.
    bpsi=p_lin(B.row(k)); bbar=p_lin(B.row(k),True)
    apsi=p_lin(A.row(k)); abar=p_lin(A.conjugate().T.row(k),True)
    bracket=add(mult(bpsi,bbar),mult(apsi,abar),
                scale(-1,mult(bpsi,apsi)),scale(-1,mult(bbar,abar)))
    return add({():B[k,k]/r},scale(r,mult(unit(k),unit(n+k))),
               scale(-1/r,bracket))
def map_source(p,C):
    out=S.zeros(D)
    for w,k in p.items():
        assert len(w)%2==0
        L=I; Rr=I
        for j in w:
            if j<n: L=L*c[j]
            else: Rr=Rr*cd[j-n]
        out+=k*r**(-len(w)//2)*L*C*Rr
    return out.applyfunc(S.simplify)
def wedge(M):
    G=S.zeros(D)
    for i in range(D):
        ii=bitset(i)
        for j in range(D):
            jj=bitset(j)
            if len(ii)==len(jj):
                G[i,j]=M.extract(ii,jj).det() if ii else 1
    return G
def mkC(B,A):
    pair=-sum((A[i,j]*c[i]*c[j] for i in range(n) for j in range(n) if A[i,j]),zero)/(2*r)
    L=I
    p=I
    for k in range(1,n//2+1):
        p=p*pair/k
        L+=p
    assert p*pair==zero
    return L*(B.det()*wedge(r*B.inv()))*L.conjugate().T
def flip(k,C):
    return c[k]*C*cd[k]+cd[k]*C*c[k]
def check_eq(x,y):
    assert (x-y).applyfunc(S.simplify)==zero
NG=NJ=NQ=NM=0
for seed in (1,2):
    B=S.eye(n)
    A=S.zeros(n)
    for i in range(n-1):
        B[i,i+1]=B[i+1,i]=R((i+seed)%3+1,17)
        A[i,i+1]=R(i+seed,19)*(1 if seed==1 else S.I)
        A[i+1,i]=-A[i,i+1]
    C=mkC(B,A)
    Ci=C.inv()
    Z=B.inv()
    assert Z[0,n-1]!=0
    # Exact B-pull and single raw resolvent multipliers. This independently
    # computes the full Gaussian using explicit exterior-power minors.
    plus=[lin((r*Z).row(k),cd)+lin((Z*A).row(k),c) for k in range(n)]
    minu=[lin((B/r+A.conjugate().T*Z*A/r).row(k),c)+lin((A.conjugate().T*Z).row(k),cd) for k in range(n)]
    for k in range(n):
        F=Fpoly(k,B,A)
        check_eq(map_source(F,C),flip(k,C))
        check_eq(C*cd[k],plus[k]*C)
        check_eq(C*c[k],minu[k]*C)
        check_eq(flip(k,C),(c[k]*plus[k]+cd[k]*minu[k])*C)
        NG+=4
    # Far support x=0 and y=4; B^-1 has nonzero element coupling their balls.
    for x,y in ((0,n-1),(n-1,0)):
        src=mult(Fpoly(x,B,A),Fpoly(y,B,A))
        literal=map_source(src,C)
        q=flip(x,flip(y,C))
        check_eq(literal,q)
        NJ+=1
        # Raw-congruence version of relative contact. Avoid taking approximate
        # J square roots; conjugate the mixed CAR by J to get the scalar.
        err=S.zeros(D)
        for b in (c[x],cd[x]):
            for a in (c[y],cd[y]):
                bs=C*b.conjugate().T*Ci
                G=(bs*a+a*bs).applyfunc(S.simplify)
                assert G==G[0,0]*I
                err+=b*G*C*a.conjugate().T
                NQ+=1
        check_eq(flip(x,C)*Ci*flip(y,C)-q,err)
        NQ+=1
    # Coincident overlapping mode: repeated Grassmann labels and naive
    # sequential flip genuinely differ; literal coincidence is necessary.
    assert map_source(mult(Fpoly(0,B,A),Fpoly(0,B,A)),C)!=flip(0,flip(0,C))
    NM+=1
# Verify the algebraic comparator's normalized large uniform-profile
# hard-pair coefficient without constructing exponential-size bit matrices.
# q=1/3, F_pi=(1-q^N)/2, matrix element squared 9M/4.
for M in (1,2,3,5,9,17,31,65):
    N=2*((max(2,M)+1)//2)
    Z=3**N+1+(2**M-2)*R(1,4)**N
    pair=R(9,4)*M*3**N/Z*(1-R(1,3)**N)/2
    assert pair>=R(1,2)*M
# Local U(1) vacuum projector kills odd intermediate individual factors
# yet complete sandwich gives nonzero vacuum matrix element.
a=S.Matrix([[0,1],[0,0]])
ad=a.T
P=S.diag(1,0); C1=S.diag(1,4)
assert P*(a*C1*ad+ad*C1*a)*P==4*P
assert P*a*P==S.zeros(2) and P*ad*P==S.zeros(2)
print(f"PASS {NG} complete one-site B-pull/multiplier identities, {NJ} independent disjoint literal Grassmann joint products, {NQ} exact raw relative CAR-contact checks, {NM} overlapping countercontrols, 8 extensive non-Wilson hard-pair controls and charged projection veto")
