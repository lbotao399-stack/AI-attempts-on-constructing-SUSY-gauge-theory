#!/usr/bin/env python3
"""Finite exact checks for R118; not an infinite-dimensional proof.
Native CAR Gaussian and signed coherent chronology are exact. The finite bit
electric kernel below is an explicitly labeled matrix-algebra fixture, not a
physical Wilson spin law or thermal estimate."""
from itertools import combinations, product
from random import Random
import sympy as s
F=s.Rational; rng=Random(118110); r=F(1,4)
def eq(a,b): return a==b or (a-b).is_zero_matrix is True
def CAR(n):
    d=2**n; cs=[]
    for j in range(n):
        C=s.zeros(d)
        for z in range(d):
            if z>>j&1:C[z^(1<<j),z]=(-1)**((z%2**j).bit_count())
        cs.append(C)
    return cs,[c.T for c in cs]
def exterior(M):
    n=M.rows; d=2**n; R=s.zeros(d)
    for k in range(n+1):
        seq=list(combinations(range(n),k))
        for ix in seq:
            x=sum(1<<i for i in ix)
            for iy in seq:
                y=sum(1<<i for i in iy)
                R[x,y]=M.extract(ix,iy).det() if k else 1
    return R
def gauss(B,A,cs):
    n=B.rows; d=2**n
    J=-sum((A[i,j]*cs[i]*cs[j] for i,j in product(range(n),repeat=2)),s.zeros(d))/(2*r)
    L=sum((J**k/s.factorial(k) for k in range(n//2+1)),s.zeros(d))
    G=exterior(r*B.inv());return L*(B.det()*G)*L.T
def row(n,i,c=1):
    u=s.zeros(1,n);u[i]=c;return u
def car(v,cs):return sum((v[0,i]*cs[i] for i in range(len(cs))),s.zeros(cs[0].rows))
def joint(C,Fx,Fy,cs,cd):
    u,v=Fx; h,w=Fy
    left=car(u,cs); left2=car(h,cs); right=car(v,cd);right2=car(w,cd)
    return left*left2*C+left*C*right2-left2*C*right+C*right*right2
def form(C,Q,cs,cd):return car(Q[0],cs)*C+C*car(Q[1],cd)
def realize(B,A,z,w,which):
    return ((z*B/r,w+z*A.T/r) if which=='a' else (z-w*A/r,w*B/r))
N_src=N_coll=N_loc=N_sand=N_spec=N_corr=0
for ap in (-1,1):
    n=4;cs,cd=CAR(n); B=2*s.eye(n);A=s.zeros(n)
    for i in range(n-1):
        sign=ap if i==1 else 1
        B[i,i+1]=B[i+1,i]=-r*sign/4
        A[i,i+1]=sign*r*(i+1)/11
        A[i+1,i]=-A[i,i+1]
    C=gauss(B,A,cs);CI=C.inv()
    # Pick a physical Gaussian with nonlocal inverse despite finite raw stencil.
    assert B.inv()[0,3]!=0
    for idx in range(n):
        for z,w in [(row(n,idx),row(n,idx,0)),(row(n,idx,0),row(n,idx)),(row(n,idx,2),row(n,idx,-3))]:
            raw=car(z,cs)+car(w,cd)
            for which in ['a','b']:
                R=realize(B,A,z,w,which)
                assert eq(form(C,R,cs,cd),C*raw if which=='a' else raw*C);N_src+=1
    for x,y in [(0,3),(3,0),(1,1),(1,2),(2,1)]:
        for X,Y in product('ab',repeat=2):
            if X=='a' and Y=='b':continue
            j0=row(n,x); j1=row(n,y); F0=realize(B,A,j0,-j0,X);F1=realize(B,A,-j1,2*j1,Y)
            b0=form(C,F0,cs,cd)*CI;a1=CI*form(C,F1,cs,cd)
            v0=car(F0[1],cd); t1=CI*car(F1[0],cs)*C
            g=v0*t1+t1*v0
            assert eq(g,g[0,0]*s.eye(C.rows))
            assert eq(joint(C,F0,F1,cs,cd),b0*C*a1-C*g);N_coll+=1
            if abs(x-y)==3:assert eq(g,s.zeros(C.rows));N_loc+=1
# Fixed finite electric algebra, shared scalar gauge dependence and full CAR.
# Choose positive gauge matrix k on a two-value gauge label, tensor identity;
# C may mix remote Fock modes and vary with gauge, not commuting with k.
n=2;cs,cd=CAR(n);d=4;Z=s.zeros(d)
Cg=[gauss(s.Matrix([[2,F(1+g,8)],[F(1+g,8),3]]),s.Matrix([[0,F(2-g,15)],[-F(2-g,15),0]]),cs) for g in (0,1)]
C=s.diag(*Cg); k=s.kronecker_product(s.Matrix([[3,1],[1,2]]),s.eye(d));K=k*k;ki=k.inv();X=k*C*k
def diag(j):return s.diag(*j)
for i,j in product(range(n),repeat=2):
    # two true gauge-dependent pair placements; keep m where it arises
    m=[F(1,2),F(-3,4)]
    fixed=diag([m[g]*cd[i] for g in (0,1)]);rat=diag([c*cd[j]*c.inv() for c in Cg])
    lower=diag([c.inv()*cs[i]*c for c in Cg]);fixr=diag([m[g]*cs[j] for g in (0,1)])
    for a,b in [(fixed,rat),(lower,fixr)]:
        true=k*C*a*K*b*C*k;P=ki*a*k*k*b*ki
        assert eq(true,X*P*X)
        assert eq(P,k*(K.inv()*a*K*b)*ki)
        assert eq(P.T,ki*b.T*k*k*a.T*ki)
        N_sand+=3
    assert not eq(fixed*K,K*fixed)
    upper=k*diag([m[g]*Cg[g]*cd[i] for g in (0,1)])*K*diag([Cg[g]*cd[j] for g in (0,1)])*k
    lowertrue=k*diag([cs[i]*Cg[g] for g in (0,1)])*K*diag([m[g]*cs[j]*Cg[g] for g in (0,1)])*k
    assert eq(upper,k*C*fixed*K*rat*C*k) and eq(lowertrue,k*C*lower*K*fixr*C*k);N_corr+=2
# Direct ordered AP-time Berezin coefficient signs for all four time marks:
# exact finite coherent fixture, not a simulated spatial gauge ensemble.
from functools import lru_cache
t=4; n=2;cs,cd=CAR(n);Bs=[];As=[];CC=[];D=s.zeros(2*n*t)
def link(a,b,val):
    D[a,b]+=val;D[b,a]-=val
ps=lambda t_,i:(2*n*t_+i)
bs=lambda t_,i:(2*n*t_+n+i)
for h in range(t):
    B=s.Matrix([[F(2)+F(h,9),F(1+h%2,7)],[F(1+h%2,7),3]])
    A=s.Matrix([[0,F(h+1,10)],[-F(h+1,10),0]])
    Bs.append(B);As.append(A);CC.append(gauss(B,A,cs))
    for i,j in product(range(n),repeat=2):
        link(bs(h,i),ps(h,j),-B[i,j]);link(ps(h,i),ps(h,j),-A[i,j]/2);link(bs(h,i),bs(h,j),-A.T[i,j]/2)
    for i in range(n):link(bs(h,i),ps((h+1)%t,i),r*(-1 if h==t-1 else 1))
@lru_cache(None)
def pf(L):
    if not L:return s.Integer(1)
    return sum((-1)**(i+1)*D[L[0],L[i]]*pf(L[1:i]+L[i+1:]) for i in range(1,len(L)) if D[L[0],L[i]])
allslots=tuple(range(D.rows))
def integral(words):
    if len(set(words))!=len(words):return 0
    rest=tuple(i for i in allslots if i not in words); w=tuple(words)+rest
    return (-1)**(t*n*(n-1)//2+sum(w[i]>w[j] for i in range(len(w)) for j in range(i+1,len(w))))*pf(rest)
def chronological(words):
    # move to sorted time, then original coherent normal order on each time;
    # every bar/psi reversal contributes its actual sign, including across slices
    order=lambda x:(x//(2*n),int(x%(2*n)>=n))
    sign=(-1)**sum(order(words[i])>order(words[j]) for i in range(len(words)) for j in range(i+1,len(words)))
    mats=[]
    for h in range(t):
        vals=[z%(2*n) for z in words if z//(2*n)==h]
        L=s.eye(2**n);R=s.eye(2**n)
        for z in vals:
            if z<n:L=L*cs[z]
            else:R=R*cd[z-n]
        mats.append(L*CC[h]*R)
    out=s.eye(2**n)
    for m in mats:out=out*m
    return sign*s.trace(out)/r**(len(words)//2)
Z0=integral(());assert Z0==chronological(())
for h,g in product(range(t),repeat=2):
    for f1,f2 in product((ps,bs),repeat=2):
        l=(f1(h,0),f1((h+1)%t,1),f2(g,1),f2((g+1)%t,0))
        assert integral(l)==chronological(l);N_corr+=1
for N,q in product((4,10,18),[F(i,9) for i in range(1,10)]):
    for _ in range(40):
        u=F(rng.randrange(-4,5),3)+s.I*F(rng.randrange(-4,5),5)
        v=F(rng.randrange(-4,5),5)+s.I*F(rng.randrange(-4,5),3)
        M=lambda z:s.simplify(z*s.conjugate(z))
        com=(1-q**N)*((M(u)-M(v))-(q*M(u)-M(v)/q))
        E=(1-q)*(1-q**(N-1))
        for g in [1,-1]:
            assert 0<=E*M(u+g*s.conjugate(v))<=2*com;N_spec+=1
print(f'PASS: {N_src} native Gaussian row realizations; {N_coll} literal ordered local products incl {N_loc} disjoint vanishing contacts; {N_sand} exact two-cut/one-full placements; {N_corr} gauge-anchor and AP four-mark chronology checks; {N_spec} complex midpoint Dirichlet comparisons.')
