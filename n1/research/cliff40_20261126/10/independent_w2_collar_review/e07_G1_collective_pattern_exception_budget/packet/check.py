from fractions import Fraction as F
from itertools import combinations,product
import json
from pathlib import Path
D=Path(__file__).parent
n=6
xs=list(product(range(n),repeat=3))
def inc(x,d):
    y=list(x);y[d]=(y[d]+1)%n;return tuple(y)
ps=[]
for x in xs:
    for i,j in combinations(range(3),2):
        ps.append(frozenset(((x,i),(x,j),(inc(x,i),j),(inc(x,j),i))))
assert len(ps)==648 and len(set(ps))==648
edges={x for p in ps for x in p}
assert len(edges)==648 and all(sum(x in p for p in ps)==4 for x in edges)
bad=0; patterns=set()
for p,q in combinations(ps,2):
    if p&q:
        assert len(p&q)==1;bad+=1
    else:patterns.add(p|q)
S=json.loads((D/'selector.json').read_text())
C=S['patterns_counts']
assert bad==3888 and len(patterns)==205740==C['n1=8,n2=0']
s=(324+bad)*4**8
s+=sum(C[f'n1=0,n2={k}']*9**k//3 for k in range(1,5))
s+=sum(C[f'n1=6,n2={k}']*4**6*9**k for k in range(2))
assert s==437444064
cap=(s+F(1,13824))/(s+10**10)
assert F(41911,10**6)<cap<F(41912,10**6)
w=json.loads((D/'conditional_anchor.json').read_text())
p=w['PB_exact_polynomial_in_u_squared']
assert all(v>0 for v in p.values()) and p['0']-1==13147134072>10**10
print(f'PASS native exact 648 plaquettes, {bad} overlaps, {len(patterns)} edge-disjoint patterns, lower {-s}, conditional weighted cap {float(cap):.15f}')
