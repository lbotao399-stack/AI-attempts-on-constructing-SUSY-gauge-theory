"""Exact original finite plaquette, clover, Wilson first-order Ward Taylor fixtures.
R128 finite Taylor identities, not a fluctuating-field estimate."""
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from pathlib import Path
from hashlib import sha1
import numpy as np
N=4;pts=list(product(range(N),repeat=4));dirs=range(4)
def at(x,i,d=1):
    y=list(x);y[i]=(y[i]+d)%N;return tuple(y)
def plaquette(A,x,n,r):
    if n==r:return 0
    return A[x,n]+A[at(x,n),r]-A[at(x,r),n]-A[x,r]
def loop(A,x,steps):
    z=0
    for r,s in steps:
        if s==1:z+=A[x,r];x=at(x,r)
        else:x=at(x,r,-1);z-=A[x,r]
    return z
def clover(A,x,n,r):
    if n==r:return F(0)
    return F(sum(loop(A,x,word) for word in (
        [(n,1),(r,1),(n,-1),(r,-1)],
        [(r,1),(n,-1),(r,-1),(n,1)],
        [(n,-1),(r,-1),(n,1),(r,1)],
        [(r,-1),(n,1),(r,1),(n,-1)])),4)
def fb(A,x,n,r):return F(plaquette(A,x,n,r)+plaquette(A,at(x,n,-1),n,r),2)
def actionjet(A,DA):
    return sum(plaquette(A,x,n,r)*plaquette(DA,x,n,r) for x in pts for n,r in combinations(dirs,2))
# Exact integer real gauge fixture at k=(pi/2,pi/2,pi,0);
# lower-anchor amplitudes (1+i,-2,1,0) with conjugate pair.
# All non-Nyquist components distinguish the two modes.
low=[(1,1),(-2,0),(1,0),(0,0)]
I4=[(1,0),(0,1),(-1,0),(0,-1)]
def realmul(a,b):return a[0]*b[0]-a[1]*b[1]
A={(x,r):2*realmul(low[r],I4[(x[0]+x[1]+2*x[2])%4]) for x in pts for r in dirs}
old={(x,r):(clover(A,x,0,r)+clover(A,at(x,r),0,r))/2 for x in pts for r in dirs}
new={(x,r):fb(A,x,0,r) for x in pts for r in dirs}
assert actionjet(A,old)==-16*N**4
assert actionjet(A,new)==0
assert all(old[x,r]==(new[at(x,r,-1),r]+2*new[x,r]+new[at(x,r),r])/4 for x in pts for r in dirs)
rng=Random(128);gc=0
for _ in range(3):
    A={(x,r):rng.randrange(-4,5) for x in pts for r in dirs}
    for nu in dirs:
        da={(x,r):fb(A,x,nu,r) for x in pts for r in dirs}
        # direct periodic quadratic gauge variational price for arbitrary field,
        # exactly zero for the diagnostic midpoint shift, without changing E14
        assert actionjet(A,da)==0
        for x,r in product(pts,dirs):
            assert (clover(A,x,nu,r)+clover(A,at(x,r),nu,r))/2 == (da[at(x,r,-1),r]+2*da[x,r]+da[at(x,r),r])/4
            gc+=1

# Modular cyclotomic field realizes exact polynomial identities on N=4 AP cover.
# 8th root omega for gauge link-midpoint or AP spin momentum.
P=97;w=next(x for x in range(2,P) if pow(x,8,P)==1 and pow(x,4,P)==P-1)
ii=pow(w,2,P);half=pow(2,-1,P)
ex=lambda j:pow(w,j%8,P)
co=lambda j:(ex(j)+ex(-j))*half%P
si=lambda j:(ex(j)-ex(-j))*half*pow(ii,-1,P)%P
assert ii*ii%P==P-1
E=np.eye(4,dtype='int64');Z=np.zeros((2,2),dtype='int64')
pauli=(np.array([[0,1],[1,0]],dtype='int64'),np.array([[0,-ii],[ii,0]],dtype='int64'),np.diag([1,-1]))
gam=[np.diag([1,1,-1,-1])]+[np.block([[Z,ii*s],[-ii*s,Z]])%P for s in pauli]
assert all(np.array_equal((g@h+h@g)%P,2*E*int(i==j)%P) for i,g in enumerate(gam) for j,h in enumerate(gam))
pm=[(E-g)*half%P for g in gam];pp=[(E+g)*half%P for g in gam]
C3=np.eye(3,dtype='int64');I12=np.eye(12,dtype='int64')
kr=lambda a,b:np.kron(a,b)%P
def ad(v):
    a,b,c=map(int,v)
    return np.array([[0,-c,b],[c,0,-a],[-b,a,0]],dtype='int64')%P
def addz(x,r,s):
    y=list(x);y[r]+=s
    return tuple(y)
def native_phase(x,j):return ex(sum(x[i]*j[i] for i in dirs))
def spin_phase_AP(x,p):
    y=tuple(u%N for u in x)
    sign=(-1)**sum(u//N for u in x)
    return sign*native_phase(y,p)%P
def cf(A,x,n,r):
    if n==r:return np.zeros(3,dtype='int64')
    s=np.zeros(3,dtype='int64')
    for steps in (
        ((n,1),(r,1),(n,-1),(r,-1)),((r,1),(n,-1),(r,-1),(n,1)),
        ((n,-1),(r,-1),(n,1),(r,1)),((r,-1),(n,1),(r,1),(n,-1))):
        y=x
        for j,d in steps:
            if d==1:s+=A(y,j);y=addz(y,j,1)
            else:y=addz(y,j,-1);s-=A(y,j)
        assert y==x
    return s*pow(4,-1,P)%P
def freeD(p,m):
    D=m*I12
    for r in dirs:D=D+kr((1-co(p[r]))*E+ii*si(p[r])*gam[r],C3)
    return D%P
nc=cl=seam=ct=0
for _ in range(96):
    k=tuple(rng.randrange(-2,3) for _ in dirs) # integer gauge half-phase exponents
    p=tuple(2*rng.randrange(N)+1 for _ in dirs) # genuine AP
    q=tuple(p[i]+2*k[i] for i in dirs)
    nu=rng.randrange(4);m=rng.randrange(P)
    a=np.array([[rng.randrange(P) for _ in range(3)] for r in dirs],dtype='int64')
    d=[2*si(x)%P for x in k];c=[co(x) for x in k]
    AA=lambda x,r:a[r]*ex(k[r])*native_phase(x,tuple(2*h for h in k))%P
    def DA(x,r):return (cf(AA,x,nu,r)+cf(AA,addz(x,r,1),nu,r))*half%P
    x=tuple(rng.choice([0,1,N-1]) for _ in dirs)
    dD=np.zeros((12,12),dtype='int64');dDelta=np.zeros((12,12),dtype='int64')
    directR=np.zeros((12,12),dtype='int64');nprime=np.zeros((12,12),dtype='int64')
    for r in dirs:
        curl=(d[nu]*a[r]-d[r]*a[nu])%P
        expected=(ii*c[nu]*c[r]*c[r]*curl)%P
        assert np.array_equal(DA(x,r),expected*ex(k[r])*native_phase(x,tuple(2*h for h in k))%P)
        cl+=1
        # Direct actual AP forward/backward other coordinate, divide output phase.
        oq=spin_phase_AP(x,q);xp=addz(x,r,1);xm=addz(x,r,-1)
        dT=AA(x,r)*spin_phase_AP(xp,p)*pow(oq,-1,P)%P
        dTm=-AA(xm,r)*spin_phase_AP(xm,p)*pow(oq,-1,P)%P
        assert np.array_equal(dT, a[r]*ex(p[r]+k[r])%P)
        assert np.array_equal(dTm, -a[r]*ex(-(p[r]+k[r]))%P)
        assert spin_phase_AP(xp,p)==spin_phase_AP(tuple((t%N if i==r else t) for i,t in enumerate(xp)),p)*(-1 if x[r]==N-1 else 1)%P
        seam+=1
        dD-=kr(pm[r],ad(dT))+kr(pp[r],ad(dTm));dD%=P
        tD=DA(x,r)*spin_phase_AP(xp,p)*pow(oq,-1,P)%P
        tDm=-DA(xm,r)*spin_phase_AP(xm,p)*pow(oq,-1,P)%P
        dDelta-=kr(pm[r],ad(tD))+kr(pp[r],ad(tDm));dDelta%=P
        if r==nu:nprime=kr(E,ad((dT-dTm)*half%P))
        pr=p[r]+k[r];B=gam[r]*co(pr)-ii*si(pr)*E
        directR+=ii*kr(B,ad((c[nu]*c[r]*c[r]-co(p[nu]+k[nu]))*curl%P))
    comm=((ii*(si(q[nu])-si(p[nu])))*dD + nprime@freeD(p,m)-freeD(q,m)@nprime)%P
    assert np.array_equal((dDelta-comm)%P,directR%P);nc+=1
    # Exact gauge-only linear jet zero for arbitrary spin-only free inverse test.
    arbitrary=np.array([[rng.randrange(P) for _ in range(4)] for _ in range(4)],dtype='int64')
    assert np.trace(kr(arbitrary,C3)@directR)%P==0;ct+=1
print(f'PASS actual E14 gauge quadratic nonzero example (-16 N^4), {gc} exact four-clover/bond-average guards and 12 arbitrary quadratic central-translation controls; {nc} full 12x12 AP modular Wilson vertex defects, {cl} actual clover tangent checks, {seam} genuine AP seam checks, {ct} color-trace linear-Wick zeros.')

# Full noncommuting SU(2) quaternion all-field identities (separate from the jets).
Q=lambda *xs:tuple(F(x) for x in xs)
ONE=Q(1,0,0,0);zero=Q(0,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def scale(s,a):return tuple(s*x for x in a)
def mul(a,b):
    w,x,y,z=a;v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def norm2(a):return sum(x*x for x in a)
def adj(u,v):return mul(mul(u,v),inv(u))
def cross(u,v):return sub(mul(u,v),mul(v,u))
def fpl(p):return scale(F(1,2),sub(p,inv(p)))
def rem(P,V):
    E=mul(cross(fpl(P),V),sub(inv(P),ONE))
    assert E[0]==0
    assert E==sub(sub(adj(P,V),V),cross(fpl(P),V))
    assert norm2(E)<=4*norm2(sub(P,ONE))**2*norm2(V)
    return E
# Distinct noncommuting rational unit quaternions, including large/negative trace.
pool=[ONE,Q(F(1,2),F(1,2),F(1,2),F(1,2)),Q(F(3,5),0,F(4,5),0),
      Q(0,1,0,0),Q(F(-3,5),F(4,5),0,0),Q(F(3,5),0,0,F(4,5)),
      Q(F(1,2),F(-1,2),F(1,2),F(-1,2))]
assert all(norm2(q)==1 for q in pool) and mul(pool[1],pool[2])!=mul(pool[2],pool[1])
U={(x,r):pool[rng.randrange(len(pool))] for x in pts for r in dirs}
def pathq(x,word):
    a=ONE
    for r,d in word:
        if d==1:a=mul(a,U[x,r]);x=at(x,r,1)
        else:x=at(x,r,-1);a=mul(a,inv(U[x,r]))
    return a
def clovq(x,n,r):
    wds=[((n,1),(r,1),(n,-1),(r,-1)),((r,1),(n,-1),(r,-1),(n,1)),
         ((n,-1),(r,-1),(n,1),(r,1)),((r,-1),(n,1),(r,1),(n,-1))]
    S=zero
    for w in wds:S=add(S,fpl(pathq(x,w)))
    return scale(F(1,4),S)
def T(A,r,s,ap=True):
    o={}
    for x in pts:
        y=at(x,r,s)
        g=U[x,r] if s==1 else inv(U[y,r])
        sign=-1 if ap and ((s==1 and x[r]==N-1) or (s==-1 and x[r]==0)) else 1
        o[x]=scale(sign,adj(g,A[y]))
    return o
def fldop(f,A,B):return {x:f(A[x],B[x]) for x in pts}
def fs(s,A):return{x:scale(s,A[x]) for x in pts}
def dif(A,B):return fldop(sub,A,B)
def plu(A,B):return fldop(add,A,B)
def Nab(A,n):return fs(F(1,2),dif(T(A,n,1),T(A,n,-1)))
def Cn(A,n):return fs(F(1,2),plu(T(A,n,1),T(A,n,-1)))
V={x:Q(0,*[rng.randrange(-3,4) for _ in range(3)]) for x in pts}
allq=allc=errors=reverse=0
for n,r in product(dirs,repeat=2):
    if n==r:continue
    Pp={x:pathq(x,((n,1),(r,1),(n,-1),(r,-1))) for x in pts}
    Pm={x:pathq(x,((n,-1),(r,1),(n,1),(r,-1))) for x in pts}
    FP={x:fpl(Pp[x]) for x in pts};FM={x:neg(fpl(Pm[x])) for x in pts}
    assert T(FP,n,-1,False)==FM
    A=fs(F(1,2),plu(FP,FM));B=fs(F(1,2),dif(FP,FM))
    Fcl={x:clovq(x,n,r) for x in pts}
    assert Fcl==fs(F(1,2),plu(A,T(A,r,-1,False)))
    Bar=fs(F(1,2),plu(Fcl,T(Fcl,r,1,False)))
    D2=fs(F(1,4),dif(plu(T(A,r,1,False),T(A,r,-1,False)),fs(2,A)))
    assert dif(Bar,A)==D2;allq+=2*len(pts)
    def delta_forward(vec):return fldop(cross,Bar,T(vec,r,1))
    def forward_R(vec):return dif(delta_forward(vec),dif(Nab(T(vec,r,1),n),T(Nab(vec,n),r,1)))
    dirR=forward_R(V)
    Tv=T(V,r,1);tp=T(T(V,n,1),r,1);tm=T(T(V,n,-1),r,1)
    Erem={x:scale(F(1,2),sub(rem(Pp[x],tp[x]),rem(Pm[x],tm[x]))) for x in pts}
    extra=plu(fldop(cross,D2,Tv),fldop(cross,A,T(dif(V,Cn(V,n)),r,1)))
    extra=dif(extra,fldop(cross,B,T(Nab(V,n),r,1)));extra=dif(extra,Erem)
    assert extra==dirR;allc+=len(pts);errors+=2*len(pts)
    # True inverse derivative and inverse commutator from the full original ordered shifts.
    dtm=fs(-1,T(delta_forward(T(V,r,-1)),r,-1))
    rminus=dif(dtm,dif(Nab(T(V,r,-1),n),T(Nab(V,n),r,-1)))
    assert rminus==fs(-1,T(forward_R(T(V,r,-1)),r,-1));reverse+=len(pts)
print(f'PASS {allq} genuine noncommuting quaternion clover/base-change guards, {allc} all-field AP ordered forward defect identities, {errors} exact quadratic plaquette remainder norms, {reverse} actual inverse-hop defect guards.')
