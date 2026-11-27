from collections import Counter, defaultdict
from itertools import product
import json
N=6
def shift(x,d):
    y=list(x); y[d]=(y[d]+1)%N
    if d==0 and x[0]==N-1:y[1]=(y[1]+1)%N
    return tuple(y)
def parity(e):
    x,d=e
    return int(d==0 and x[0]==N-1)
def plaquette(x,d,j):
    return ((x,d,1),(shift(x,d),j,1),(shift(x,j),d,-1),(x,j,-1))
def row(loop):
    coefficients=Counter(); b=0
    for x,d,sg in loop:
        e=(x,d); c=parity(e)
        coefficients[e]+=(-1)**b*(sg if sg==1 or c==0 else 1)
        b^=c
    assert b==0
    return dict(coefficients)
def axis_tree(start):
    for j in range(start,4):
        for rest in product(range(N),repeat=4-j):
            x=(0,)*j+rest
            if x[j]<N-1:yield x,j
tree=set(axis_tree(0))
assert len(tree)==N**4-1 and all(not parity(e) for e in tree)
plaquettes={}
for d in range(3):
    for rest in product(range(N),repeat=4-d):
        x=(0,)*d+rest
        if x[d]<N-1:
            for j in range(d+1,4):plaquettes[x,d,j]=row(plaquette(x,d,j))
    for x,j in axis_tree(d+1):
        xx=list(x);xx[d]=N-1; xx=tuple(xx)
        plaquettes[xx,d,j]=row(plaquette(xx,d,j))
assert len(plaquettes)==3885
uses=defaultdict(set)
for k,r in plaquettes.items():
    for e,a in r.items():
        if a and e not in tree:uses[e].add(k)
seen=set();counts=[]
for d in range(3):
    count=0
    for e,ks in sorted(list(uses.items()),key=lambda a:a[0][0],reverse=True):
        if e[1]!=d or e[0][d]!=N-1 or any(e[0][:d]):continue
        if not ks:continue
        assert len(ks)==1,(e,ks)
        k=next(iter(ks)); assert k[1]==d and k[0][d]==N-1
        assert abs(plaquettes[k][e])==1
        for f in plaquettes[k]:uses[f].discard(k)
        assert k not in seen; seen.add(k); count+=1
    assert count==N**(3-d)-1
    for t in range(N-1,0,-1):
        for p in product(range(N),repeat=3-d):
            x=(0,)*d+(t,)+p
            for j in range(d+1,4):
                e=(x,j);ks=uses[e]
                assert len(ks)==1,(e,ks)
                k=next(iter(ks)); assert k[1]==d and k[0][d]==t-1
                assert abs(plaquettes[k][e])==1
                for f in plaquettes[k]:uses[f].discard(k)
                assert k not in seen; seen.add(k);count+=1
    counts.append(count)
assert seen==set(plaquettes) and not any(uses.values())
print(json.dumps(dict(label="N6 odd screw AP original signed normalizer",axial_tree_links=len(tree),unit_phase_eliminations_by_axis=counts,total=len(seen),fixed_plaquette_offsets_irrelevant=True),indent=2))
