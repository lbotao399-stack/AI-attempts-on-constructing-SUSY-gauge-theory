"""Independent literal orbit test in the binary tetrahedral subgroup of SU(2)."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product, combinations
from fractions import Fraction
import json
from pathlib import Path

N=36
def step(x, a, s):
    return tuple((v+s)%N if j==a else v for j,v in enumerate(x))

def edgepath(x, steps):
    result=[]
    for a,s in steps:
        y=step(x,a,s)
        result.append(((x if s==1 else y,a),s))
        x=y
    return result

@cache
def quat(e):
    group=[tuple(2*s if j==k else 0 for j in range(4)) for k in range(4) for s in [-1,1]]
    group+=list(product([-1,1],repeat=4))
    return group[sha256(repr(e).encode()).digest()[0]%24]
def mul(q,r):
    a,b,c,d=q; w,x,y,z=r
    n=(a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y+c*w+d*x-b*z,a*z+b*y+d*w-c*x)
    assert all(i%2==0 for i in n)
    return tuple(i//2 for i in n)

def leaves(x):
    out=[]
    for a,b in combinations(range(4),2):
        walk=[(a,1),(b,1),(a,-1),(b,-1)]
        for i in range(4):
            out.append(edgepath(x,walk[i:]+walk[:i]))
    return out

def holonomy(walk, starred=()):
    q=(2,0,0,0)
    for e,sgn in walk:
        r=quat(e)
        if sgn<0: r=(r[0],)+tuple(-i for i in r[1:])
        if e in starred: r=tuple(-i for i in r)
        q=mul(q,r)
    return q

def test(x):
    ls=leaves(x)
    origin=tuple((x,a) for a in range(4))+tuple((step(x,a,-1),a) for a in range(4))
    starset=set(origin)
    literal=[holonomy(walk) for walk in ls]
    ends=[[origin.index(e) for e,s in l if e in starset] for l in ls]
    assert all(len(t)==2 for t in ends) and len({frozenset(t) for t in ends})==24
    rows=[]; exact=[]
    for signs in product([1,-1],repeat=8):
        cut={origin[i] for i,v in enumerate(signs) if v==-1}
        h=[holonomy(w,cut) for w in ls]
        ex=sum(q[0]*2 for q in h)
        row=[len(signs),ex,tuple(sum(q[j] for q in h[4*i:4*i+4]) for i in range(6) for j in (1,2,3))]
        rows.append(row)
        weights=[signs[j]*signs[k] for j,k in ends]
        assert h==[tuple(z*c for c in q) for z,q in zip(weights,literal)]
        if signs[0]>0: exact.append(row)
    emin=min(r[1] for r in rows)
    def sums(rs):
        w=[N**(r[1]-emin) for r in rs]
        return (sum(w),[sum(a*r[2][i] for a,r in zip(w,rs)) for i in range(18)])
    full_sums=sums(rows); short=sums(exact)
    assert full_sums[0]==2*short[0] and full_sums[1]==[2*x for x in short[1]]
    return rows,short,emin

def check_pair():
    # Both sides of the temporal seam enter the origin star.
    src,u,um=test((0,35,0,1)); snk,v,vm=test((13,5,2,35))
    z=0; val=0
    for a in src:
        for b in snk:
            w=N**(a[1]+b[1]-um-vm)
            z+=w
            # Bilinear with fixed color/spin-channel coefficients.
            val+=w*sum((j+3)*y*t for j,(y,t) in enumerate(zip(a[2],b[2])))
    expect=sum((j+3)*y*t for j,(y,t) in enumerate(zip(u[1],v[1])))
    assert val and val*u[0]*v[0]==z*expect
    return dict(period=N,source_leaf_count=24,source_sign_patterns=256,sink_sign_patterns=256,literal_paired_patterns=65536,compressed_patterns_each=128,average_sha256=sha256(str(Fraction(val,z)).encode()).hexdigest())

data=check_pair()
print(json.dumps(data,indent=2))
