#!/usr/bin/env python3
"""Independent exact AP Berezin chronological pair signs and H-inner algebra."""
import sympy as S
from functools import lru_cache
from itertools import product
R=S.Rational
n=2;d=4;r=R(1,4);I=S.eye(d);zz=S.zeros(d)
cs=[]
for j in range(n):
    a=S.zeros(d)
    for k in range(d):
        if k>>j&1:a[k^(1<<j),k]=(-1)**sum((k>>l)&1 for l in range(j))
    cs.append(a)
cd=[a.T for a in cs]
def makeC(B,A):
    M=r*B.inv()
    G=S.diag(1,1,1,1)
    G[1:3,1:3]=M
    G[3,3]=M.det()
    L=I-sum((A[i,j]*cs[i]*cs[j] for i in range(n) for j in range(n)),zz)/(2*r)
    return L*(B.det()*G)*L.T
def source(C,kind,j):
    return (cs[j]*C if kind==0 else C*cd[j])/S.sqrt(r)
def parity(word):
    return (-1)**sum(x>y for i,x in enumerate(word) for y in word[i+1:])
Npair=Ncyclic=0
for Nt in (2,4):
    B=[S.Matrix([[2+R(t,5),R(1+t%2,7)],[R(1+t%2,7),3]]) for t in range(Nt)]
    A=[S.Matrix([[0,R(1+t,11)],[-R(1+t,11),0]]) for t in range(Nt)]
    C=[makeC(B[t],A[t]) for t in range(Nt)]
    Ldim=2*n*Nt
    Q=S.zeros(Ldim)
    p=lambda t,j:2*n*t+j
    b=lambda t,j:2*n*t+n+j
    def add(a,b,q):
        if a==b:return
        Q[a,b]+=q;Q[b,a]-=q
    for t in range(Nt):
        for i,j in product(range(n),repeat=2):
            add(b(t,i),p(t,j),-B[t][i,j])
            add(p(t,i),p(t,j),-A[t][i,j]/2)
            add(b(t,i),b(t,j),-A[t].T[i,j]/2)
        for j in range(n):add(b(t,j),p((t+1)%Nt,j),r*(-1 if t==Nt-1 else 1))
    @lru_cache(None)
    def pf(ids):
        if not ids:return S.Integer(1)
        a=ids[0];sum_=0
        for i in range(1,len(ids)):
            q=Q[a,ids[i]]
            if q:sum_+=(-1)**(i+1)*q*pf(ids[1:i]+ids[i+1:])
        return sum_
    full=tuple(range(Ldim))
    # Convert canonical ascending-all-psi/all-bar volume per slice to
    # native product of psi_i barpsi_i pairs, fixed orientation only.
    norm=(-1)**(Nt*n*(n-1)//2)
    def integral(word):
        if len(set(word))!=len(word):return 0
        rem=tuple(x for x in full if x not in word)
        return norm*parity(tuple(word)+rem)*pf(rem)
    def trprod(mats):
        v=I
        for a in mats:v=v*a
        return S.trace(v)
    assert integral(())==trprod(C)
    for t in range(Nt-1):
        for i,j,ki,kj in product(range(n),range(n),range(2),range(2)):
            w=((p if ki==0 else b)(t,i),(p if kj==0 else b)(t+1,j))
            mats=list(C);mats[t]=source(C[t],ki,i);mats[t+1]=source(C[t+1],kj,j)
            assert integral(w)==trprod(mats)
            assert integral(w[::-1])==-trprod(mats)
            Npair+=2
    # Original AP closure: the last hop carries the explicit seam minus.
    for i,j in product(range(n),repeat=2):
        w=(b(Nt-1,i),p(0,j));m=list(C)
        m[-1]=source(C[-1],1,i);m[0]=source(C[0],0,j)
        assert integral(w)==-trprod(m)
        Ncyclic+=1
# Nonconstant spatial profile, native AP temporal/spatial shifts and full 4-spin algebra.
I2=S.eye(2);I4=S.eye(4);I=S.I;z2=S.zeros(2)
eps=S.Matrix([[0,1],[-1,0]])
sig=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
g0=S.diag(1,1,-1,-1)
gs=[(z2.row_join(I*s)).col_join((-I*s).row_join(z2)) for s in sig]
g5=g0*gs[0]*gs[1]*gs[2]
Cch=z2.row_join(eps).col_join(eps.row_join(z2))
def AP(n):
    U=S.zeros(n)
    for x in range(n):U[x,(x+1)%n]=-1 if x==n-1 else 1
    return U
kt=4;ks=4;ns=kt*ks
Ts=S.kronecker_product(S.eye(kt),AP(ks))
Tt=S.kronecker_product(AP(kt),S.eye(ks))
xx=S.kronecker_product
large=S.eye(4*ns)
C=xx(Cch,S.eye(ns));Ci=C.inv()
G0=xx(g0,S.eye(ns));G5=xx(g5,S.eye(ns))
Pp=(I4+g0)/2;Pm=(I4-g0)/2
H=xx(Pm,Tt)+xx(Pp,Tt.T);Hd=H.conjugate().T
Delta=xx(I4,(Tt-Tt.T)/2)
assert Delta==-G0*(H-Hd)/2
Nalg=0
for s in range(3):
    g=gs[s]
    f=S.diag(*[R(1+x%3,5) if t==1 else 0 for t in range(kt) for x in range(ks)])
    v=(Ts.T*f-f*Ts)/2;w=(f*Ts+Ts.T*f)/2
    Bs=xx(I4,v)+xx(g,w)
    Bs0=-xx((I4-g)/2,f*Ts)+xx((I4+g)/2,Ts.T*f)
    assert Bs==Bs0
    sharp=lambda A:Ci*A.T*C
    assert sharp(Bs)==-Bs
    a=G0*Bs
    aq=sharp(a)
    assert aq==Bs*G0 and S.trace(a)==0
    Kin=-(Bs*G0*H+G0*H*Bs)/4
    Kout=(Bs*G0*Hd+G0*Hd*Bs)/4
    krev=(Bs*Delta+Delta*Bs)/2
    assert Kin+Kout==krev
    Ds=R(4)*large-xx((I4-g)/2,Ts)-xx((I4+g)/2,Ts.T)
    D=Ds-H
    site=-(aq*Ds+Ds*a)/4
    assert Kin==site+(aq*D+D*a)/4
    assert sharp(site)==site
    assert site.conjugate().T==G5*site*G5
    Pin=G5*G0
    assert Pin*site*Pin.inv()==-site
    Nalg+=8
print(f"PASS {Npair} independent AP Berezin chronological odd pair sign controls, {Ncyclic} explicit AP wrap controls, {Nalg} exact nonconstant AP reverse projector/EOM/Pin coefficient identities")
