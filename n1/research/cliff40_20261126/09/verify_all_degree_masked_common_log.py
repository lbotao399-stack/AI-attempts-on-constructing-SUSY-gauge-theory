#!/usr/bin/env python3
"""Exact rational finite algebra controls; no numerical physical q_K claim."""
from fractions import Fraction as Q
from random import Random
rng=Random(208143)
# Even exterior polynomials on six physical tags; disjoint mask products carry sign.
def q(c): return {0:Q(c)} if c else {}
def add(a,b):
    o=a.copy()
    for k,v in b.items():
        o[k]=o.get(k,Q(0))+v
        if not o[k]: del o[k]
    return o
def sc(c,a): return {k:c*v for k,v in a.items() if c*v}
def mul(a,b):
    o={}
    for i,x in a.items():
      for j,y in b.items():
        if i&j: continue
        z=sum((j&((1<<k)-1)).bit_count() for k in range(6) if i>>k&1)&1
        o[i|j]=o.get(i|j,Q(0))+(-1 if z else 1)*x*y
    return {k:v for k,v in o.items() if v}
def zeros(n,m): return [[{} for j in range(m)] for i in range(n)]
def eye(n): return [[q(i==j) for j in range(n)] for i in range(n)]
def madd(a,b): return [[add(x,y) for x,y in zip(r,s)] for r,s in zip(a,b)]
def msc(c,a): return [[sc(c,x) for x in r] for r in a]
def mm(a,b):
    o=zeros(len(a),len(b[0]))
    for i in range(len(a)):
      for k in range(len(b)):
       if a[i][k]:
        for j in range(len(b[0])): o[i][j]=add(o[i][j],mul(a[i][k],b[k][j]))
    return o
def mtrace(a):
    o={}
    for i in range(len(a)): o=add(o,a[i][i])
    return o
def msub(a,b): return madd(a,msc(-1,b))
def rect(a,rr,cc): return [[a[i][j] for j in cc] for i in rr]
def lift(a): return [[q(x) for x in r] for r in a]
def inv0(a):
    n=len(a); a=[list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        p=next((i for i in range(j,n) if a[i][j]),None)
        if p is None: return None
        a[j],a[p]=a[p],a[j]; au=a[j][j]; a[j]=[v/au for v in a[j]]
        for i in range(n):
            if i!=j:
                r=a[i][j]; a[i]=[u-r*v for u,v in zip(a[i],a[j])]
    return [r[n:] for r in a]
def ninv(e): # (I+e)^-1, e positive even nilpotent
    r=t=eye(len(e))
    for k in range(1,4): t=msc(-1,mm(t,e)); r=madd(r,t)
    assert mm(madd(eye(len(e)),e),r)==eye(len(e)); return r
def trlog(e):
    r={}; t=eye(len(e))
    for k in range(1,4): t=mm(t,e); r=add(r,sc(Q((-1)**(k+1),k),mtrace(t)))
    return r
def skew(n):
    a=[[0]*n for i in range(n)]
    for i in range(n):
      for j in range(i+1,n): a[i][j]=rng.randrange(-4,5);a[j][i]=-a[i][j]
    return a
def dskew(n):
    a=zeros(n,n)
    for i in range(n):
      for j in range(i+1,n):
        v={}
        for _ in range(3):
            u,w=rng.sample(range(6),2); v=add(v,{(1<<u)|(1<<w):Q(rng.randrange(-2,3))})
        a[i][j]=v;a[j][i]=sc(-1,v)
    return a
for t in range(120):
    n=rng.choice([4,6]); S=sorted(rng.sample(range(n),rng.choice([2,3]))); full=list(range(n)); m=len(S)
    ds=[]; gs=[]; rs=[]; ks=[]; ns=[]; gds=[]
    for side in range(2):
        while (g:=inv0(skew(n))) is None: pass
        g=lift(g); d=dskew(m); r=rect(g,S,S); e=mm(r,d); k=madd(eye(m),e); N=ninv(e)
        D=zeros(n,n)
        for i,x in enumerate(S):
            for j,y in enumerate(S): D[x][y]=d[i][j]
        direct=mm(ninv(mm(g,D)),g)
        w=msub(g,mm(mm(mm(rect(g,full,S),d),N),rect(g,S,full)))
        assert direct==w
        assert N==msub(eye(m),mm(rect(w,S,S),d))
        ds.append(d); gs.append(g); rs.append(r); ks.append(k); ns.append(N); gds.append(w)
    hg=msub(ks[1],ks[0]); mark=mm(ns[0],hg)
    assert ns[1]==mm(ninv(mark),ns[0])
    assert add(trlog(msub(ks[1],eye(m))),sc(-1,trlog(msub(ks[0],eye(m)))))==trlog(mark)
# Boundary SPD rational compression, and exact resolvent split.
for t in range(220):
    n=rng.randrange(3,9); A=list(range(1,n-1)); J=[0,n-1]; K=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n): K[i][i]=Q(rng.randrange(5,9))
    for i in range(n-1): K[i][i+1]=K[i+1][i]=Q(-1)
    g=lift(inv0(K)); c=lift(inv0([[K[i][j] for j in A] for i in A])); k=lift(K)
    assert msub(c,rect(g,A,A))==mm(mm(c,rect(k,A,J)),rect(g,J,A))
    Kh=[[K[i][j]+(Q(1,10) if i==j else 0) for j in A] for i in A]; ch=lift(inv0(Kh))
    diff=madd(mm(mm(ch,msub(rect(k,A,A),lift(Kh))),c),mm(mm(c,rect(k,A,J)),rect(g,J,A)))
    assert msub(ch,rect(g,A,A))==diff
# Exact same-held conditional tower after multiplying the deterministic relative inverse;
# tests all possible good/cold patterns with rational positive scalar law.
for t in range(500):
    weights=[[Q(rng.randrange(1,8)) for _ in range(3)] for _ in range(4)]
    vals=[[Q(rng.randrange(-12,13)) for _ in range(3)] for _ in range(4)]
    g=[rng.randrange(2) for _ in range(4)]; C=Q(rng.choice([-3,-2,-1,1,2,3])); Qref=Q(rng.randrange(-3,4))/C
    z=sum(map(sum,weights)); lhs=sum(weights[i][j]*vals[i][j]/C for i in range(4) for j in range(3))/z
    ts=[sum(w*v/C for w,v in zip(rows,vs))/sum(rows) for rows,vs in zip(weights,vals)]
    rhs=1+(Qref-1)+sum(weights[i][j]*((1-g[i])*(vals[i][j]/C-Qref)+g[i]*(ts[i]-Qref)) for i in range(4) for j in range(3))/z
    assert lhs==rhs
print('PASS 120 exact exterior source-slot Woodbury/trace-log comparisons; 220 principal boundary/resolvent; 500 exact relative held towers')
