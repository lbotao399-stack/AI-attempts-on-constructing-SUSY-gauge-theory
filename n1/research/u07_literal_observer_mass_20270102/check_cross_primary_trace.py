#!/usr/bin/env python3
"""Exact finite algebra diagnostics; not a generated physical field sample."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial
import random

def inv(a):
    n=len(a)
    t=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        k=next(i for i in range(j,n) if t[i][j])
        t[j],t[k]=t[k],t[j]
        t[j]=[x/t[j][j] for x in t[j]]
        for i in range(n):
            if i!=j:
                t[i]=[x-t[i][j]*y for x,y in zip(t[i],t[j])]
    return [row[n:] for row in t]

def windows(positions, patches, active, rows, off):
    entries,means={},{}
    n=len(rows)
    for i in positions:
        P=patches[i]
        L=lambda r,x:rows[r][x] if x in active else 0
        gram=[[sum(L(r,x)*L(r,y) for r in range(n))+(x==y and x not in active)
              for y in P] for x in P]
        s=[sum(L(r,x)*off[r] for r in range(n)) for x in P]
        G=inv(gram)
        c=[G[j][P.index(i)] for j in range(len(P))]
        entries[i]=dict(zip(P,c))
        means[i]=-sum(x*y for x,y in zip(c,s))
    cov=[[(entries[i].get(j,0)+entries[j].get(i,0))/2 for j in positions] for i in positions]
    return means,cov

rnd=random.Random(0xD102)
# Common loc 1,4,5; common patches leave 2 inactive. Additional
# outside locations are different, including one entirely different
# row offset that is identically zero on all common patches.
T=[1,4,5]
P={1:[1,2,4],4:[1,2,4,5],5:[2,4,5]}
n=9
for case in range(100):
    rows=[[int(i==j) for j in range(n)] for i in range(n)]
    # add a few incident signed rows with small rational values
    rows += [[rnd.randrange(-2,3)*Q(1,30) for _ in range(n)] for _ in range(5)]
    rows += [[0,0,0,0,0,0,0,1,0]]
    rows2=[r[:] for r in rows]
    for r in rows2:
        for j in [0,3,6,7,8]:
            r[j]=rnd.randrange(-3,4)
    f=[Q(rnd.randrange(-7,8),9) for _ in rows]
    f2=f[:]; f2[-1]=Q(991)
    A={0,1,4,5,6}; B={1,4,5,7,8}
    m,C=windows(T,P,A,rows,f)
    for tp in permutations(T):
        m2,C2=windows(tp,P,B,rows2,f2)
        p=[tp.index(x) for x in T]
        assert m==m2
        assert C==[[C2[i][j] for j in p] for i in p]
        Q0,Q1=inv(C),inv(C2)
        assert Q0==[[Q1[i][j] for j in p] for i in p]
print("600 common physical-window mean/covariance/precision checks PASS")

# Original omitted correction positive multiplicity support only.
# Each missing regular tuple enters once even if hitting multiple flags.
X={0:{1,2},1:{2,3},2:{8,9},3:{10},4:{3,11}}
F=[{1,3},{2,3}]
O=[a for a,xx in X.items() if any(xx&b for b in F)]
for m in product(range(4),repeat=len(O)):
    mult=dict(zip(O,m))
    active={a:k for a,k in zip(O,m) if k}
    fac=lambda d:__import__('functools').reduce(lambda x,k:x*Q(1,factorial(k)),d.values(),Q(1))
    assert fac(mult)==fac(active)==fac({**mult,7:0,8:0})
    copies=lambda d:sorted(a for a,k in d.items() for _ in range(k))
    assert copies(mult)==copies(active)==copies({**mult,7:0,8:0})
    assert len(O)==3
print("64 exact restored multiplier/copy-list checks PASS")

# Local presence admissibility cannot be replaced by global admission.
U=(1,1); V=(1,0); retained=lambda u:u[0]
local=lambda u:Q(7) if u[0] else Q(0)
global_gate=lambda u:Q(7) if all(u) else Q(0)
assert retained(U)==retained(V) and local(U)==local(V)
assert global_gate(U)!=global_gate(V)
# Exact auxiliary integration retains missing branch mass; never
# condition on selected presence.
law=[(Q(1,3),False,Q(0)),(Q(2,3),True,Q(5))]
assert sum(p*v for p,present,v in law if present)==Q(10,3)
print("local presence and unconditioned auxiliary diagnostics PASS")
