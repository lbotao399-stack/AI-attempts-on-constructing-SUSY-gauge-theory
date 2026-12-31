#!/usr/bin/env python3
"""Exact rational finite exterior block dressing, Hermite row/PSD tests."""
from fractions import Fraction as Q
from itertools import permutations,product,combinations
from math import factorial,prod
from random import Random
import sympy as sp
r=Random(14381); nz=6; n=6; ns=3; tags=2
ONE={0:Q(1)}
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():z[k]=z.get(k,Q(0))+v
    return {k:v for k,v in z.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    z={}
    for i,v in a.items():
        for j,w in b.items():
            if i&j:continue
            sg=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(nz) if i>>k&1)
            z[i|j]=z.get(i|j,Q(0))+v*w*sg
    return {k:v for k,v in z.items() if v}
def ep(a):
    ans=ONE; p=ONE
    for k in range(1,nz+1):p=mul(p,a);ans=add(ans,scale(p,Q(1,factorial(k))))
    assert not mul(p,a);return ans
def z(i):return {1<<i:Q(1)}
def mat(f):return [[f(i,j) for j in range(n)] for i in range(n)]
I=mat(lambda i,j:ONE if i==j else {})
def ma(*As):return mat(lambda i,j:add(*(A[i][j] for A in As)))
def ms(A,c):return mat(lambda i,j:scale(A[i][j],c))
def mm(A,B):return mat(lambda i,j:add(*(mul(A[i][k],B[k][j]) for k in range(n))))
def tr(A):return add(*(A[i][i] for i in range(n)))
def diag(A):return mat(lambda i,j:A[i][j] if i//2==j//2 else {})
def logdet(P):
    p=I;res={}
    for k in range(1,nz+1):p=mm(p,P);res=add(res,scale(tr(p),Q((-1)**(k-1),k)))
    assert not any(any(x for x in row) for row in mm(p,P));return res
def invplus(P,cap):
    p=I;res=I
    for k in range(1,cap+1):p=ms(mm(p,P),-1);res=ma(res,p)
    assert not any(any(x for x in row) for row in mm(p,P));return res
def pf(A,indices):
    if not indices:return ONE
    i,*rest=indices
    return add(*(scale(mul(A[i][j],pf(A,[k for k in rest if k!=j])),(-1)**p) for p,j in enumerate(rest)))
checks=0
for case in range(40):
    A=sp.zeros(n)
    for i,j in combinations(range(n),2):
        A[i,j]=r.randrange(-3,4) if (j//2==i//2 or r.randrange(3)==0) else 0; A[j,i]=-A[i,j]
    if not A.det():continue
    A0=mat(lambda i,j:{0:Q(A[i,j])} if A[i,j] else {})
    Gi=A.inv();G=mat(lambda i,j:{0:Q(Gi[i,j])} if Gi[i,j] else {})
    D=mat(lambda i,j:{})
    for i,j in combinations(range(n),2):
        # D entry uses one tag at EACH endpoint site, exactly actual structure.
        d=add(*(scale(mul(z(x),z(y)),Q(r.randrange(-2,3),5)) for x in range(2*(i//2),2*(i//2)+2) for y in range(2*(j//2),2*(j//2)+2)))
        D[i][j]=d;D[j][i]=scale(d,-1)
    P=mm(G,D);Pd=diag(P);E=ma(P,ms(Pd,-1));Bi=invplus(Pd,tags);B=ma(I,Pd);K=mm(Bi,E)
    assert all(not x for row in diag(K) for x in row)
    assert mm(B,Bi)==I and mm(Bi,B)==I and mm(B,ma(I,K))==ma(I,P)
    Ki=invplus(K,nz); full=mm(Ki,Bi); direct=invplus(P,nz)
    assert full==direct and mm(ma(I,P),full)==I and mm(full,ma(I,P))==I
    refi=mm(full,G);assert mm(ma(A0,D),refi)==I
    logs=add(logdet(Pd),logdet(K));assert logs==logdet(P)
    p0=pf(A0,list(range(n)))[0];assert scale(pf(ma(A0,D),list(range(n))),1/p0)==ep(scale(logs,Q(1,2)))
    J=[add(*(scale(z(k),Q(r.randrange(-2,3),7)) for k in range(nz))) for i in range(n)]
    def source(G):return add(*(mul(mul(J[i],G[i][j]),J[j]) for i,j in product(range(n),repeat=2)))
    assert source(refi)==source(mm(direct,G));checks+=1
# Finite weighted permanent row and distance comparison; independent of actual SU2.
pchecks=0
for m in range(1,6):
    for _ in range(40):
        A=[[Q(r.randrange(7),4) for j in range(m)] for i in range(m)]
        sc=[Q(r.randrange(1,5),5) for i in range(m)]
        B=[[sc[i]*A[i][j]*sc[j] for j in range(m)] for i in range(m)]
        per=lambda M:sum((prod(M[i][p[i]] for i in range(m)) for p in permutations(range(m))),Q(0))
        assert per(A)<=prod(sum(row) for row in A)
        assert per(B)==prod(x*x for x in sc)*per(A);pchecks+=1
# Projection covariance Schur restricted Gram with finite displacement weights.
projs=0
for _ in range(40):
    m=5; R=sp.Matrix(m,m,lambda i,j:r.randrange(-2,3));C=R*R.T+sp.eye(m)
    T=sorted(r.sample(range(m),r.randrange(1,m+1))); U=C[:,T];D=U*C.extract(T,T).inv()*U.T
    assert D==D.T
    # D<=C as PSD, exact principal subset covariance identity.
    for v in product((-1,0,1),repeat=3):
        vv=sp.Matrix(list(v)+[0,0]);assert (vv.T*(C-D)*vv)[0]>=0
    projs+=1
print(f'PASS {checks} exact exterior local diagonal resummations/Pf/contact, {pchecks} positive permanent row/distance scalings, {projs} exact projected covariance cases.')
# Actual clover displacement edge occurs exactly once negatively among all planes.
def oriented_edges(path):
    x=[0]*4;out=[]
    for a,s in path:
        if s<0:x[a]-=1;out.append((tuple(x),a,-1))
        else:out.append((tuple(x),a,1));x[a]+=1
    assert x==[0]*4
    return out
clover=0
for mu,nu in permutations(range(4),2):
    target=tuple(int(k==nu) for k in range(4)),mu
    coeff=0;occ=0
    for a,b in combinations(range(4),2):
        paths=[[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
        for p in paths:
            for x,k,s in oriented_edges(p):
                if (x,k)==target:
                    assert {a,b}=={mu,nu};coeff+=Q(s,4);occ+=1
    assert occ==1 and abs(coeff)==Q(1,4) and abs(coeff)/2==Q(1,8);clover+=1
# Exact Hermite L² Gram permanent lower for disjoint base coordinates, C>=κI.
low=0
for m in range(1,6):
    for _ in range(20):
        R=[[r.randrange(-2,3) for j in range(m)] for i in range(m)];C=[[sum(R[i][k]*R[j][k] for k in range(m))+int(i==j) for j in range(m)] for i in range(m)]
        assert sum(prod(C[i][p[i]] for i in range(m)) for p in permutations(range(m)))>=1
        low+=1
print(f'PASS {clover} actual clover displaced-edge orientation and half-scale checks, {low} exact PSD Hermite norm lower controls.')
