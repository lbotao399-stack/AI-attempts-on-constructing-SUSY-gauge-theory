"""Exact algebra controls, not a finite numerical Yang-Mills chart proof."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import sympy as sp

def subsets(xs):
    return [frozenset(v) for n in range(len(xs)+1) for v in combinations(xs,n)]
def union(ids,support):
    return frozenset().union(*(support[i] for i in ids))
def compatible(ids,support):
    return all(not support[i]&support[j] for i,j in combinations(ids,2))
def components(ids,support):
    todo=set(ids); out=[]
    while todo:
        comp={todo.pop()}
        while True:
            new={j for j in todo if support[j]&union(comp,support)}
            if not new: break
            comp|=new; todo-=new
        out.append(frozenset(comp))
    return frozenset(out)

# Exhaustively check real signed weights, exact flag coverage, arbitrary
# overlap and minimal baseline (no mark-only deletion).
sets=subsets(list(range(3)))[1:]
cases=0
for supports0 in product(sets,repeat=4):
    X=dict(enumerate(supports0)); M=list(X); weights=[F(2,5),F(-1,7),F(3,11),F(5,13)]
    for flags in subsets(list(range(3))):
        Csets=[c for c in subsets(M) if compatible(c,X) and union(c,X)&flags==flags]
        if not Csets: continue
        for B0 in Csets:
            if any(not X[i]&flags for i in B0): continue
            rest=[i for i in M if i not in B0]
            touch={i:frozenset(b for b in B0 if X[b]&X[i]) for i in rest}
            Y={i:X[i]|union(touch[i],X) for i in rest}
            Dspec=[]
            for E in subsets(rest):
                if not E or not compatible(E,X) or len(components(E,Y))!=1: continue
                D=frozenset().union(*(touch[e] for e in E))
                if union(E,X)&flags!=union(D,X)&flags: continue
                Dspec.append(E)
            Z=sum((prod(weights[i] for i in c) for c in Csets),F(0))
            Z2=F(0); seen=set()
            for G in subsets(Dspec):
                if not all(not union(a,Y)&union(b,Y) for a,b in combinations(G,2)): continue
                E=frozenset().union(*G); D=frozenset().union(*(touch[i] for i in E))
                c=(B0-D)|E
                assert c in Csets and c not in seen
                seen.add(c)
                assert components(E,Y)==G
                rel=F(prod(weights[e] for e in E))/prod(weights[b] for b in D)
                Z2+=rel*prod(weights[b] for b in B0)
            assert seen==set(Csets) and Z2==Z, (X,flags,B0,Csets,Dspec,seen,Z,Z2)
            cases+=1
print("exact reference-cover bijection and signed partition:",cases,"cases")

# Guard may fail outside a ticket's true support while individual scalar
# terms do not vanish. Multiplication before expansion still exact.
for x in (0,1):
    guard=bool(x); old_terms=[F(1),F(x-1)]
    raw=F(17,3) if x==0 else F(3,2)
    guarded=raw if guard else F(1)
    assert sum(old_terms)*raw==sum(t*guarded for t in old_terms)
    if not guard:
        assert old_terms[0]!=0 and raw!=guarded
print("guard exactness outside signed ticket support: PASS")

# Real chart-like primitive regrouping with three independent binary
# coordinates: old and new terms factor only after merging overlaps.
X={0:{0},1:{2},2:{0,1},3:{1,2}}
X={k:frozenset(v) for k,v in X.items()}
def mark(i,z):
    return F(1+sum(z[j] for j in X[i]),(i+2))
def integrated(ids):
    return sum((prod(mark(i,z) for i in ids) for z in product((0,1),repeat=3)),F(0))/8
for ids in subsets(list(X)):
    assert integrated(ids)==prod(integrated(c) for c in components(ids,X))
assert integrated({0,2})!=integrated({0})*integrated({2})
print("primitive connected regrouping with overlap negative control: PASS")

# Cold containment inequality and seed counting, exact integer bounds.
for B in (100,101,200):
    s=B//4
    for k in range(1,s+1):
        d=k+2; R=d+40*B
        assert d<=B and R<=41*B and R+(10*B+d)<=52*B<=500*B
        assert d+10*B+1<=12*B
print("packet cold containment/parent root count: PASS")

# Small absolute gas prices do not control normalized rough source response.
eps,delta,z=sp.symbols("eps delta z",positive=True)
Z=eps*(1+z)-eps*(1-delta)
assert sp.simplify((sp.diff(Z,z)/Z).subs(z,0)-1/delta)==0
print("absolute-to-relative rough budget negative control: PASS")
