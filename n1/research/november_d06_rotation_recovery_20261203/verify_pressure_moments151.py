#!/usr/bin/env python3
"""Exact finite conditional mean, local moment projection and physical price algebra."""
from fractions import Fraction as F
from math import comb
from hashlib import sha1
from pathlib import Path
import random
import sys

pins={
'actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
'marked_boundary_cross150.md':'511f5cb87c7653d460154547170c112f4163b6b6',
}
for name,pin in pins.items():
    b=(Path(sys.argv[1])/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin

rng=random.Random(151)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return [x+y for x,y in zip(a,b)]
def scale(a,t): return [t*x for x in a]
def sub(a,b): return add(a,scale(b,-1))
def mean(v): return [sum(x)/F(len(v)) for x in zip(*v)]
def mv(A,v): return [dot(row,v) for row in A]
def cov(v):
    n=len(v[0])
    return [[sum(x[i]*x[j] for x in v)/F(len(v)) for j in range(n)] for i in range(n)]
def quad(A,v): return dot(v,mv(A,v))
def ave(v): return sum(v)/F(len(v))

# Small rational analogue: several exterior labels, independent clumped
# interiors within each label. Test identity for arbitrary symmetric kernels.
n=12
checks=0
for rep in range(20):
    means=[ [F(rng.randint(-6,6)) for _ in range(n)] for _ in range(3)]
    # Two 6-site free cells; independent zero-mean signs given label.
    rows=[]; preds=[]; innov=[]
    for m in means:
        u=[F(rng.randint(-5,5)) for _ in range(6)]+[F(0)]*6
        v=[F(0)]*6+[F(rng.randint(-5,5)) for _ in range(6)]
        for i in (-1,1):
            for j in (-1,1):
                e=add(scale(u,i),scale(v,j))
                rows.append(add(m,e)); preds.append(m); innov.append(e)
    center=mean(rows)
    rows=[sub(x,center) for x in rows]; preds=[sub(x,center) for x in preds]
    C,T,P=map(cov,(rows,preds,innov))
    for i in range(n):
        for j in range(n):
            assert C[i][j]==T[i][j]+P[i][j]
            if i//6!=j//6: assert P[i][j]==0
            checks+=1

    # Unaligned 4-site macro partition, degree-1 moment family.
    # Non-unit mutually orthogonal rational profiles; projection is explicit.
    w=[]
    for start in range(0,n,4):
        for z in ([1,1,1,1],[-3,-1,1,3]):
            w.append([F(z[k-start]) if start<=k<start+4 else F(0) for k in range(n)])
    assert all(dot(w[i],w[j])==0 for i in range(len(w)) for j in range(i))
    def proj(x):
        y=[F(0)]*n
        for wi in w:
            y=add(y,scale(wi,dot(x,wi)/dot(wi,wi)))
        return y
    K=[[F(rng.randint(-5,5)) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i): K[i][j]=K[j][i]
    for x in preds:
        px=proj(x)
        assert proj(px)==px
        assert all(dot(sub(x,px),wi)==0 for wi in w)
        a=[dot(x,wi)/dot(wi,wi) for wi in w]
        assert quad(K,px)==sum(a[i]*a[j]*dot(wi,mv(K,wj)) for i,wi in enumerate(w) for j,wj in enumerate(w))
        assert quad(T,x)-quad(T,px)==dot(sub(x,px),mv(T,x))+dot(px,mv(T,sub(x,px)))
        checks+=4
    assert ave([quad(K,x) for x in rows])==ave([quad(K,x) for x in preds])+ave([quad(K,x) for x in innov])
    checks+=1

assert comb(15,4)==1365
assert -2+F(1,4)*12==1
for eta in (F(1,100), F(1,17),F(1,2)):
    assert 2-4*F(1,2)==0
    assert 4*(-F(1,12)-eta)+F(1,3)==-4*eta
print(f"PASS {len(pins)} Git blob source pins; {checks} rational finite covariance and projection checks; 1365 degree-11 four-dimensional moment channels; physical exponents.")
