#!/usr/bin/env python3
"""Exact bounded fixtures for the R166 F4 held graph and Bloch Schur."""
from itertools import combinations, product
from fractions import Fraction as Q
from collections import deque

def color(v,i):
    t=0
    for j in range(4):
        if v>>j&1: t ^= j
    r=2^(v.bit_count()&1)
    return t ^ ((0,1,2,3) if r==1 else ((0,2,3,1) if r==2 else (0,3,1,2)))[i]
def components(n,held):
    points=set(product(range(n), repeat=4))
    counts=[]
    while points:
        x=points.pop(); q=deque([x]); k=1
        while q:
            x=q.popleft(); v=sum((x[i]&1)<<i for i in range(4))
            for i in range(4):
                if color(v,i) not in held: continue
                for step in (-1,1):
                    y=list(x);y[i]=(y[i]+step)%n;y=tuple(y)
                    if y in points: points.remove(y);q.append(y);k+=1
        counts.append(k)
    return sorted(counts)
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def abs2(a): return a[0]**2+a[1]**2
def phase(t): return ((1-t*t)/(1+t*t),2*t/(1+t*t))
zero=(0,0);one=(1,0)
def curl(A,z,v,i,j):
    return plus(sub(mul(z[i],A[v^(1<<i),j]),A[v,j]),sub(A[v,i],mul(z[j],A[v^(1<<j),i])))
def rank_mod(m):
    p=101;n=len(m[0]);h=0
    for j in range(n):
        k=next((k for k in range(h,len(m)) if m[k][j]%p),None)
        if k is None: continue
        m[h],m[k]=m[k],m[h];v=pow(m[h][j]%p,-1,p)
        m[h]=[(x*v)%p for x in m[h]]
        for k in range(h+1,len(m)):
            v=m[k][j]%p
            if v:m[k]=[(a-v*b)%p for a,b in zip(m[k],m[h])]
        h+=1
    return h
g=fc=0
faces=list((v,i,j) for v in range(16) for i,j in combinations(range(4),2))
for held in combinations(range(4),2):
    left=set(range(16)); comps=[]
    while left:
        w=left.pop(); S={w};q=[w];axes=set()
        while q:
            v=q.pop()
            assert sum(color(v,i) in held for i in range(4))==2
            for i in range(4):
                assert color(v,i)==color(v^(1<<i),i)
                if color(v,i) not in held:continue
                axes.add(i);u=v^(1<<i)
                if u in left:left.remove(u);S.add(u);q.append(u)
        assert len(S)==8 and axes==set(range(4));comps.append(S)
    assert len(comps)==2
    active=[(v,i) for v in range(16) for i in range(4) if color(v,i) not in held]
    assert len(active)==32
    # Exact positive lower rank via F_101, upper rank via known kernel vector.
    rows=[]
    for v,i,j in faces:
        h={(v^(1<<i),j):1,(v,j):-1,(v,i):1,(v^(1<<j),i):-1}
        rows.append([h.get(e,0) for e in active])
    assert rank_mod(rows)==31
    for n in (4,6,8,10):
        assert components(n,held)==[n**4//2]*2
        g+=1
    xi={v:1 if v in comps[0] else -1 for v in range(16)}
    for z in product([phase(Q(0)),phase(Q(1,100)),phase(Q(-1,10))],repeat=4):
        assert all(abs2(t)==1 for t in z)
        A={(v,i):sub(mul(z[i],(xi[v^(1<<i)],0)),(xi[v],0)) for v in range(16) for i in range(4)}
        assert all(curl(A,z,*f)==zero for f in faces)
        for v,i in A:
            if (v,i) not in active:
                assert A[v,i]==mul(sub(z[i],one),(xi[v],0))
                assert plus(A[v,i],mul(z[i],A[v^(1<<i),i]))==mul(sub(mul(z[i],z[i]),one),(xi[v],0))
        A={e:a if e in active else zero for e,a in A.items()}
        eta2=max(abs2(sub(zz,one)) for zz in z)
        assert sum(abs2(curl(A,z,*f)) for f in faces)<=6*16*16*eta2
        for c in set(range(4))-set(held):
            assert sum(abs2(a) for (v,i),a in A.items() if color(v,i)==c)>0
        fc+=1
assert g==24 and fc==486
print("R166 exact: all six pairs, 24 lifted graphs, six flat modular ranks, 486 rational Bloch curl/trial fixtures PASS")
