#!/usr/bin/env python3
"""Exact finite history/Grassmann controls; no full physical lattice simulation."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import factorial,isqrt
import sympy as s
R=Random(143208)
J=s.Matrix([[0,1],[-1,0]])
def C(n): return s.kronecker_product(s.eye(n),J)
def lift(Q): return s.kronecker_product(Q,s.eye(2))
def qmat(n,m):
    Q=s.zeros(m,n)
    for j in range(n):
        Q[j%m,j]=s.Rational(R.randrange(0,3),6)
    return lift(Q)
def simp(M): return M.applyfunc(s.simplify)
def eq(A,B): return A==B or simp(A-B)==s.zeros(A.rows,A.cols)
def fixture(ns,Ls):
    qs=[qmat(a,b) for a,b in zip(ns,ns[1:])]
    X=s.Matrix(ns[0],ns[0],lambda i,j:s.Rational(R.randrange(-2,3),4))
    D0=lift(s.eye(ns[0])+X*X.T)
    Ds=[D0]; Ss=[D0.inv()]
    for L,Q in zip(Ls,qs):
        D=Ds[-1]; M=D+Q.T*Q
        Dn=L*(s.eye(Q.rows)-Q*M.inv()*Q.T)
        Sn=(s.eye(Q.rows)+Q*Ss[-1]*Q.T)/L
        assert eq(Dn.inv(),Sn)
        Ds.append(Dn); Ss.append(Sn)
    for i in range(1,len(ns)):
        P=s.eye(2*ns[0]); b=1
        for r in range(i): P=qs[r]*P;b*=Ls[r]
        N=s.zeros(2*ns[i])
        for r in range(1,i+1):
            Pr=s.eye(2*ns[r]); br=1
            for k in range(r,i): Pr=qs[k]*Pr;br*=Ls[k]
            N+=Pr*Pr.T/(br*Ls[r-1])
        E=P*Ss[0]*P.T/b
        assert eq(N+E,Ss[i])
        assert all(N[2*x+a,2*y+b]==0 for x,y in product(range(ns[i]),repeat=2) if x!=y for a,b in product(range(2),repeat=2))
    offsets=[0]
    for n in ns:offsets.append(offsets[-1]+2*n)
    A=s.zeros(offsets[-1]);T=s.eye(offsets[-1])
    A[:2*ns[0],:2*ns[0]]=C(ns[0])*D0
    covs=[Ss[0]*C(ns[0]).inv()]
    for i,(L,Q) in enumerate(zip(Ls,qs)):
        a,b,c=offsets[i:i+3]
        A[a:b,a:b]+=Q.T*C(ns[i+1])*Q
        A[b:c,b:c]+=L*C(ns[i+1])
        A[a:b,b:c]+=-isqrt(L)*Q.T*C(ns[i+1])
        A[b:c,a:b]+=(isqrt(L)*Q.T*C(ns[i+1])).T
        for r in range(i+1):
            t0,t1=offsets[r:r+2]
            T[b:c,t0:t1]=Q*T[a:b,t0:t1]/isqrt(L)
        covs.append(C(ns[i+1]).inv()/L)
    assert A.T==-A
    H=T*s.diag(*covs)*T.T
    assert eq(A*H,s.eye(A.rows)) and H.T==-H
    for i,n in enumerate(ns):
        a,b=offsets[i:i+2]
        assert eq(H[a:b,a:b],Ss[i]*C(n).inv())
        for j in range(i+1,len(ns)):
            c,d=offsets[j:j+2]
            Tr=s.eye(2*n)
            for k in range(i,j): Tr=qs[k]*Tr/isqrt(Ls[k])
            assert eq(H[a:b,c:d],Ss[i]*C(n).inv()*Tr.T)
    f=offsets[-2];Ht=H[f:,f:]
    Hc=H[:f,:f]-H[:f,f:]*Ht.inv()*H[f:,:f]
    mean=H[:f,f:]*Ht.inv()
    assert eq(Hc,A[:f,:f].inv())
    assert eq(mean,-A[:f,:f].inv()*A[:f,f:])
    assert eq(Ht.inv(),C(ns[-1])*Ds[-1])
    return A,Hc,mean,Ht.inv(),f

for _ in range(70):
    ns=[4,2,1] if _%2 else [5,3,2,1]
    Ls=[R.choice([9,25]) for j in range(len(ns)-1)]
    fixture(ns,Ls)
print('exact reduced-spin noncoisometric full history/retained Schur fixtures:',70)

# Signed exterior polynomial, all internal coordinates first, then true
# external terminal and source coordinates. Integrate exact original
# unnormalized Gaussian and compare normalized source polynomial.
def Fq(x): return F(int(s.numer(x)),int(s.denom(x)))
def add(a,b):
    c=dict(a)
    for I,v in b.items():
        c[I]=c.get(I,0)+v
        if not c[I]: del c[I]
    return c
def scale(a,v): return {I:c*v for I,c in a.items() if c*v}
def parity(I,J): return (-1)**sum((J&((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
def mul(a,b):
    c={}
    for I,v in a.items():
        for K,w in b.items():
            if not I&K: c=add(c,{I|K:v*w*parity(I,K)})
    return c
def mon(i,j,v):
    if i==j or not v:return {}
    return {(1<<i)|(1<<j):v if i<j else -v}
def qexp(A,n):
    P={}
    for i in range(n):
        for j in range(n):P=add(P,mon(i,j,-Fq(A[i,j])/2))
    return P
def expo(P,n):
    a={0:F(1)}; t=a
    for k in range(1,n+1):
        t=scale(mul(t,P),F(1,k))
        if not t: break
        a=add(a,t)
    return a
def integrate(P,f):
    mask=(1<<f)-1
    return {I>>f:c for I,c in P.items() if I&mask==mask}
def pf(A,idx):
    if not idx:return F(1)
    if len(idx)%2:return F(0)
    return sum((-1)**(j+1)*Fq(A[idx[0],idx[j]])*pf(A,idx[1:j]+idx[j+1:]) for j in range(1,len(idx)))

# Direct polynomial integration after the same terminal retained field.
for _ in range(65):
    A,Hc,mean,Htinv,f=fixture([2,1,1],[9,25])
    n=A.rows; c=n-f; e=3; total=n+e
    Fm=s.Matrix(e,f,lambda i,j:s.Rational(R.randrange(-2,3),5))
    base=expo(qexp(A,n),total)
    body=integrate(base,f)[0]
    shift=Fm*mean
    contact=Fm*Hc*Fm.T
    source={}
    for i in range(e):
        for j in range(f): source=add(source,mon(n+i,j,Fq(Fm[i,j])))
    actual=scale(integrate(mul(base,expo(source,total)),f),1/body)
    target=qexp(Htinv,c)
    for i in range(e):
        for j in range(c):target=add(target,mon(c+i,j,Fq(shift[i,j])))
    for i in range(e):
        for j in range(e):target=add(target,mon(c+i,c+j,-Fq(contact[i,j])/2))
    assert actual==expo(target,c+e)
    # Exact original nonlinear selected odd source times three different
    # earlier field slots, all in the same conditional Wick. Keep source
    # last in the original ordered external basis.
    ix=sorted(R.sample(range(f),3)); mask=sum(1<<x for x in ix)
    Fnl={0:F(1),mask|(1<<n):F(2,7)}
    an=scale(integrate(mul(base,Fnl),f),1/body)
    w={}
    for flags in product([False,True],repeat=3):
        # pick unshifted slots with original order; moving them left
        # through shifted odd mean fields has the exact permutation sign
        un=[ix[i] for i,b in enumerate(flags) if b]
        mov=sum(1 for j in range(3) if flags[j] for k in range(j) if not flags[k])
        v=F((-1)**mov)*pf(Hc,un)
        p={0:v}
        for j in range(3):
            if not flags[j]:
                p=mul(p,{1<<k:Fq(mean[ix[j],k]) for k in range(c) if mean[ix[j],k]})
        w=add(w,p)
    wx=add({0:F(1)},scale(mul(w,{1<<c:F(1)}),F(2,7)))
    assert an==mul(expo(qexp(Htinv,c),c+e),wx)
print('exact full linear mixed source contacts/nonlinear same-field Berezin controls:',65,65)

# Exact finite compact grade envelope, same positive mixtures and all degrees.
for _ in range(180):
    n=8; idx=[(i,j) for i in range(n) for j in range(i+1,n)]
    hist=[]
    for h in range(3):
        P={}
        for i,j in idx: P=add(P,mon(i,j,F(R.randrange(-1,2),4)))
        hist.append(P)
    A=sum(max(abs(P.get((1<<i)|(1<<j),0)) for P in hist) for i,j in idx)
    Q={}
    for P in hist: Q=add(Q,scale(expo(P,n),F(1,3)))
    for j in range(n//2+1):
        val=sum(abs(a) for I,a in Q.items() if I.bit_count()==2*j)
        assert val<=A**j/factorial(j)
    X=add(Q,{0:F(-1)});inv={0:F(1)};log={};term={0:F(1)}
    for j in range(1,n//2+1):
        term=mul(term,X)
        inv=add(inv,scale(term,(-1)**j));log=add(log,scale(term,F((-1)**(j+1),j)))
    assert mul(inv,Q)=={0:F(1)}
    bd=4*(1+2*(1+A))**(n//2+1)
    assert max(sum(abs(a) for a in P.values()) for P in [Q,inv,log])<=bd
print('positive exact mixture local inverse/log grade envelopes:',180)

for _ in range(400):
    Ls=[R.choice([9,25,49]) for __ in range(R.randrange(1,7))]
    b=1; noise=F(0)
    for L in Ls:
        b*=L; noise=(1+noise)/L; assert noise<=F(1,2)
    A=F(R.randrange(0,50),R.randrange(1,20))
    assert b**4*F(1,b*b)**2*A/b==A/b
    if b>=4*A: assert F(1,2)+A/b<=F(3,4)
    r=F(R.randrange(1,30),9)
    assert b**4*F(1,b*b*isqrt(b))*r==b*isqrt(b)*r
print('nested noise/row cancellation/late gate/flat radius dilation:',400)
