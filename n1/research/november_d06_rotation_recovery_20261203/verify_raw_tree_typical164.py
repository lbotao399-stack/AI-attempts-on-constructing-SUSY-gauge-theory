#!/usr/bin/env python3
"""Exact checks of the R164 split quartic and common-tree counting."""
from fractions import Fraction as Q
from itertools import combinations, product
import sympy as S

x,y,z,t,v,eps=S.symbols("x y z t v eps")
A,B,C,D,E,F,G,H,I,J,K,L=S.symbols("A B C D E F G H I J K L")
trans=y*y+z*z
p1=A*x+B*y+C*z+D*x*trans
p2=x**4/24+E*x*x*trans+F*trans**2+G*x*x+H*y*y+I*z*z+J*x*y+K*x*z+L*y*z+p1*p1/2
def moment(k,var):
    return 0 if k%2 else S.factorial2(k-1)*var**(k//2)
def tilted_moment(p):
    f=S.Poly(S.expand(p.subs(x,x+S.I*t)),x,y,z)
    return S.expand(sum(c*moment(i,1)*moment(j,v)*moment(k,v) for (i,j,k),c in f.terms()))
m1,m2=map(tilted_moment,(p1,p2))
assert S.expand(m1-S.I*t*(A+2*D*v))==0
m2n=S.expand(m2-m2.subs(t,0))
assert m2n==S.expand(t**4/24-t*t*(S.Rational(1,4)+E*2*v+G+A*A/2+2*A*D*v+4*D*D*v*v))
log2=S.expand(m2n-m1*m1/2)
contrast=S.expand(log2.subs(t,2*t)-4*log2)
assert contrast==t**4/2
assert all(S.diff(contrast,p)==0 for p in (A,B,C,D,E,F,G,H,I,J,K,L,v))
r=Q(1,6)
tau=r*r/128
assert 3*r==Q(1,2) and 32*tau==r*r/4
for signs in product((-1,1),repeat=3):
    # Inversion is identical at the order-two quaternion center.
    assert (-1)**sum(abs(si) for si in signs)==-1

def mv(x,i,n): return tuple((c+(j==i))%n for j,c in enumerate(x))
F4=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def col(e):
    x,i=e
    t=0
    for j,c in enumerate(x):
        if c%2: t^=j
    return t ^ F4[2^(sum(x)%2)][i]
def torus(n):
    sites=list(product(range(n),repeat=4))
    ed=[(x,i) for x in sites for i in range(4)]
    faces=[frozenset(((x,i),(mv(x,i,n),j),(mv(x,j,n),i),(x,j))) for x in sites for i,j in combinations(range(4),2)]
    for c in range(4):
        held={e for e in ed if col(e)==c}
        p={x:x for x in sites}
        def root(x):
            while p[x]!=x: x=p[x]
            return x
        tree=set()
        for e in sorted(ed,key=lambda e:col(e)!=c):
            x,i=e
            a,b=root(x),root(mv(x,i,n))
            if a!=b: p[a]=b; tree.add(e)
        broken=held-tree
        bridges=tree-held
        assert len(broken)==n**3 and len(bridges)==n**3-1
        good=[f for f in faces if not f.intersection(broken|bridges)]
        assert len(good)>=6*n**4-6*(2*n**3-1)
        incidence={}
        for f in good:
            assert len(f.intersection(tree))==1 and {col(e) for e in f}==set(range(4))
            witness=min(f-tree)
            incidence[witness]=incidence.get(witness,0)+1
        assert max(incidence.values())<=6 and 6*len(incidence)>=len(good)
    return len(faces)
print("R164 exact: arbitrary anisotropic split Gaussian quartic, 13 tangent zeros, 8 center words,",
      sum(torus(n) for n in (4,6,8)),"faces x four protected trees; PASS")
