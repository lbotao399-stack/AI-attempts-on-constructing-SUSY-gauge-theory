#!/usr/bin/env python3
"""Exact finite geometry, moving-frame and rare-event Ward controls."""
from fractions import Fraction as F
from random import Random
from itertools import combinations, product
from math import prod
rng=Random(106303)
def edge(x,a,s,N):
    y=list(x); y[a]=(y[a]+s)%N
    return (tuple(x) if s==1 else tuple(y),a),tuple(y)
def square(x,i,j,si,sj,N):
    e1,y=edge(x,i,si,N);e2,z=edge(y,j,sj,N);e3,w=edge(z,i,-si,N);e4,v=edge(w,j,-sj,N)
    assert v==x
    return (e1,e2,e3,e4),e2
geom=0
for N in (16,22,31):
 for J in (1,2,4):
  for i,j,k in product(range(4),repeat=3):
   if len({i,j,k})!=3:continue
   for si,sj,sk in product((-1,1),repeat=3):
    x=tuple(rng.randrange(N) for _ in range(4))
    piv=[]; reads=[];stalk=[];y=x
    for l in range(J):
        a,p=square(y,i,j,si,sj,N);b,q=square(y,i,k,si,sk,N)
        piv.extend((p,q));reads.extend((set(a),set(b)))
        if l+1<J:
            for _ in range(3):
                e,y=edge(y,i,si,N);stalk.append(e)
    assert len(piv)==len(set(piv))
    assert all(p in reads[q] and all(p not in r for h,r in enumerate(reads) if h!=q) and p not in stalk for q,p in enumerate(piv))
    # Every construction is in the transverse plane avoiding any active e-direction.
    active=next(a for a in range(4) if a not in (i,j,k))
    assert all(e[1]!=active for r in reads for e in r) and all(e[1]!=active for e in stalk)
    geom+=1
def V(*x):return tuple(F(v) for v in x)
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm2(a):return dot(a,a)
def scale(a,s):return tuple(x*s for x in a)
def skew(a):x,y,z=a;return [[F(0),-z,y],[z,F(0),-x],[-y,x,F(0)]]
def matcol(A,x):return tuple(dot(row,x) for row in A)
def add(A,B):return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(r,s) for s in zip(*B)] for r in A]
def outer(a,b):return [[x*y for y in b] for x in a]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def det(A):
    A=[row[:] for row in A];n=len(A);d=F(1)
    for i in range(n):
        p=next((j for j in range(i,n) if A[j][i]),None)
        if p is None:return F(0)
        if p!=i:A[i],A[p]=A[p],A[i];d=-d
        q=A[i][i];d*=q
        for j in range(i+1,n):
            f=A[j][i]/q
            for k in range(i,n):A[j][k]-=f*A[i][k]
    return d
def inv(A):
    n=len(A);U=[row+b for row,b in zip(A,I(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if U[j][i])
        U[i],U[p]=U[p],U[i]
        q=U[i][i];U[i]=[v/q for v in U[i]]
        for j in range(n):
            if j!=i:
                f=U[j][i];U[j]=[a-f*b for a,b in zip(U[j],U[i])]
    return [row[n:] for row in U]
def gram(cols):
    return mm(tr(cols),cols)
def rot():
    t=V(*(rng.randrange(-4,5) for _ in range(3))); d=1+norm2(t);w=(1-norm2(t))/d;x,y,z=scale(t,2/d)
    return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]
def hatvec(R):return ((R[2][1]-R[1][2])/2,(R[0][2]-R[2][0])/2,(R[1][0]-R[0][1])/2)
rnk=0; tangent=0
for _ in range(90):
    xs=[];ys=[];bx=F(0);by=F(0)
    for i in range(3):
        a,b=hatvec(rot()),hatvec(rot());c=cross(a,b);xs += [a,b,c];bx=max(bx,norm2(c)/2)
        a,b=hatvec(rot()),hatvec(rot());c=cross(a,b);ys += [a,b,c];by=max(by,norm2(c)/2)
    if not bx or not by:continue
    R=rot();sx=gram(xs);sy=gram(ys);xi=V(1,-2,3)
    for X,b in ((sx,bx),(sy,by)):
        test=sub(X,[[b*t for t in row] for row in I(3)])
        for n in (1,2,3):
            for J in combinations(range(3),n):assert det([[test[i][j] for j in J] for i in J])>=0
    ws=[]
    for v,u in product(xs,ys):
        ru=matcol(R,u);w=cross(ru,v);ws.append(w)
        assert dot(v,matcol(mm(skew(xi),R),u))==dot(xi,w)
        # The derivative of the backward transporter R^T is -R^T[ξ]_×.
        assert tr(mm(skew(xi),R))==[[-z for z in row] for row in mm(tr(R),skew(xi))]
        tangent+=1
    A=gram(ws)
    D=sub(A,[[2*bx*by*t for t in row] for row in I(3)])
    for n in (1,2,3):
        for J in combinations(range(3),n):assert det([[D[i][j] for j in J] for i in J])>=0
    # C^+ = W^T (WW^T)^(-2) W, and W C^+ W^T=I, with no spectral floating point.
    Ai=inv(A);W=tr(ws);Cp=mm(mm(tr(W),mm(Ai,Ai)),W)
    assert mm(mm(W,Cp),tr(W))==I(3)
    rnk+=1
# Independent conditional Ward projection finite model: exact conditional full mean zero,
# restrict by a hard event that may even remove entire exterior cells.
events=0; nonzero=0
for rows,cols in product(range(2,8),range(2,7)):
 for _ in range(15):
    mu=[[F(rng.randrange(1,10)) for j in range(cols)] for i in range(rows)]
    T=sum(map(sum,mu));mu=[[x/T for x in a] for a in mu]
    S=[[F(rng.randrange(-7,8)) for j in range(cols)] for i in range(rows)]
    for i in range(rows):
        S[i][-1]=-sum(mu[i][j]*S[i][j] for j in range(cols-1))/mu[i][-1]
        assert sum(mu[i][j]*S[i][j] for j in range(cols))==0
    G=[[rng.randrange(3)>0 for j in range(cols)] for i in range(rows)]
    e=sum(mu[i][j] for i,j in product(range(rows),range(cols)) if not G[i][j])
    if e==1:continue
    M=max(abs(z) for row in S for z in row)
    law=[];Z=[]
    for i in range(rows):
        p=sum(mu[i][j] for j in range(cols) if G[i][j])
        if not p:continue
        score=sum(mu[i][j]*S[i][j] for j in range(cols) if G[i][j])/p
        bad=sum(mu[i][j]*S[i][j] for j in range(cols) if not G[i][j])
        assert p*score==-bad
        law.append(p/(1-e));Z.append(score)
    assert sum(law)==1
    L1=sum(p*abs(z) for p,z in zip(law,Z));L2=sum(p*z*z for p,z in zip(law,Z))
    assert L1<=M*e/(1-e) and L2<=M*M*e/(1-e)
    if L1:nonzero+=1
    events+=1
print(f"PASS {geom} distinct private-pivot guarded transverse incidence tests, {rnk} full rank Gram/pseudoinverse PSD controls, {tangent} exact adjoint forward/backward tangents, {events} hard-event conditional Ward tests ({nonzero} genuinely nonzero defects)")
