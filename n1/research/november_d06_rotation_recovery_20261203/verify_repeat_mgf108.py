#!/usr/bin/env python3
"""Exact R108 common-offset comparison, geometry and dimensional budget replay."""
from pathlib import Path
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
import runpy
# Reuse the *pinned original word sorter*, with exact all-row verification as a prerequisite.
here=Path(__file__).resolve().parent
pinned=here/'verify_lift_mgf107.py'
if not pinned.is_file(): pinned=here.parent/'r107_research'/'verify_lift_mgf107.py'
m=runpy.run_path(str(pinned))
fill, edges, inverse, reduce, walk=m['fill'],m['edges'],m['inverse'],m['reduce'],m['walk']
o=(0,)*4

def stem(r):return [a+1 for a in range(4) for _ in range(r[a])]
def path(v,ax,r):return edges(stem(r)+[ax+1]*3+[-a for a in stem(r)[::-1]],v)
expected={0:3,3:9,6:18,9:21,12:18,15:9,18:3}
hc=0; nc=0
for ax in range(4):
    hist=Counter()
    for r in product(range(3),repeat=4):
        row=stem(r)+[ax+1]*3+[-a for a in stem(r)[::-1]]+[-ax-1]*3
        hist[len(fill(row))]+=1; hc+=1
    assert hist==expected and sum(k*k*v for k,v in hist.items())==81*99
for ax,bx in combinations(range(4),2):
    a=walk(walk(walk(o,ax+1),ax+1),ax+1);b=walk(walk(walk(o,bx+1),bx+1),bx+1)
    for r in product(range(3),repeat=4):
        ea,eab,ec,ed=path(o,ax,r)[0],path(a,bx,r)[0],path(b,ax,r)[0],path(o,bx,r)[0]
        root=edges(stem(r))[0];sq=edges([ax+1]*3+[bx+1]*3+[-ax-1]*3+[-bx-1]*3,r)[0]
        assert reduce(ea+eab+inverse(ec)+inverse(ed))==reduce(root+sq+inverse(root));nc+=1
# Actual periodic square occurrence count. Use each orientation and all possible coarse anchors/r.
ct=0
for N in (12,15):
    for ax,bx in combinations(range(4),2):
        cnt=Counter()
        for v in product(range(0,N,3),repeat=4):
            for r in product(range(3),repeat=4):
                for i,j in product(range(3),repeat=2):
                    w=tuple((v[k]+r[k]+(i if k==ax else j if k==bx else 0))%N for k in range(4))
                    cnt[w]+=1
        assert len(cnt)==N**4 and set(cnt.values())=={9};ct+=len(cnt)
assert F(45*9,81)==5 and 5+5*6*14==425 and 405+5*4*99==2385
nr=0
for beta in (F(7),F(11,2),F(33)):
    l=beta/120;h=1/beta
    for j in range(1,18):
        B=beta*F(j+2,j+3);old=l;l=min(B/60,l/425);h=2385*h+60/B
        assert 425*l<=old and 30*l/B<=F(1,2)
        nr+=1
print(f'PASS {hc} original row histograms, {nc} exact common-offset noncommuting plaquette word identities, {ct} fine-face periodic multiplicity counts, {nr} dimensional recursion budgets')
