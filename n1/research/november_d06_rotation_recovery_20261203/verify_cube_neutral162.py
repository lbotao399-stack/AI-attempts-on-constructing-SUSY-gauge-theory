#!/usr/bin/env python3
"""Exact sign and rational fixtures; does not generate or sample gauge laws."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product,permutations
from pathlib import Path
from sys import argv

assert len(argv)==5, "usage: verify_cube_neutral162.py pinned_inputs raw coefficient repair"
D, raw, coeff, repair = map(Path, argv[1:])
PINS = {
    D/'far_candidate.md':'690f98573a880ecdf6849b63c49adbe3049f7804',
    D/'actual_quantitative_maxwell.md':'501831e0ab5fa1987532bb0e93731e3199a712a7',
    D/'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
    D/'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
    raw:'15482a393b2ca18d1d523ead66fcf19e6a856640',
    coeff:'c8035c3a3ea8e2b7a5e8154e3f395bf4f496f0ec',
    repair:'420c98b95c251f6af84c06dd17b8fa60c9236b03',
}
for p,w in PINS.items():
    b=p.read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==w,p

def tm(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def square(A): return sum(v*v for r in A for v in r)
N=list(range(6))
Id=[[Q(i==j) for j in N] for i in N]
Op=[[Q((i+3)%6==j) for j in N] for i in N]
PA=[[(Id[i][j]-Op[i][j])/2 for j in N] for i in N]
PB=[[(Id[i][j]+Op[i][j])/2-Q(1,6) for j in N] for i in N]
S=[[Q((i<j)-(i>j)) for j in N] for i in N]
for i,j in product(N,repeat=2):
    assert tm(PA,PB)[i][j]==0
    assert tm(PA,PA)[i][j]==PA[i][j]
    assert tm(PB,PB)[i][j]==PB[i][j]
assert square(tm(tm(PA,S),PA))==6
assert square(tm(tm(PA,S),PB))==square(tm(tm(PB,S),PA))==0
assert square(tm(tm(PB,S),PB))==Q(2,3)

normals=((0,-1,0),(0,0,1),(-1,0,0),(0,1,0),(0,0,-1),(1,0,0))
orbit={key:set() for key in ('same','opposite','adjacent')}
for p in permutations(range(3)):
    for s in product((-1,1),repeat=3):
        ix=[normals.index(tuple(s[k]*v[p[k]] for k in range(3))) for v in normals]
        for typ,i,j in (('same',0,0),('opposite',0,3),('adjacent',0,1)):
            orbit[typ].add((ix[i],ix[j]))
        assert all((ix[i]+3)%6==ix[(i+3)%6] for i in N)
assert {k:len(v) for k,v in orbit.items()}=={'same':6,'opposite':6,'adjacent':24}

def c(x): return Q(9,2)*(2+x)**2+Q(9,8)*(2-x)**2
for j in range(81):
    x=Q(j,40)
    G=[[2 if a==b else -x if Op[a][b] else (x-2)/4 for b in N] for a in N]
    assert all(sum(r)==0 for r in G)
    # Independent, uncompressed four-index Gaussian contraction.
    got=Q(3,4)*sum(S[a][b]*S[d][e]*G[a][d]*G[b][e] for a,b,d,e in product(N,repeat=4))
    assert got==c(x)
assert c(Q(16,81))==Q(37013,1458)
assert (20+8+8)/Q(4)==9
assert 4 * (4/Q(9)**2)==Q(16,81)
assert Q(1,2)+Q(1,8)==Q(5,8)

def vadd(a,b): return tuple(x+y for x,y in zip(a,b))
def vmul(r,a): return tuple(r*x for x in a)
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def tsum(v): return tuple(sum(y) for y in zip(*v))
def cubic(z,B):
    q=vmul(Q(1,2), tsum(cross(z[i],z[j]) for i,j in product(N,repeat=2) if i<j))
    Z=tuple(x for a in z for x in a)
    return B(Z,q*6)

for m in range(1,141):
    z=[tuple(Q((i*j+17*m*i+7*j*m*m+2*m)%31-15, m%5+1) for j in range(3)) for i in N]
    d=vmul(Q(1,6),tsum(z)); u=[vadd(e,vmul(-1,d)) for e in z]
    assert tsum(u)==(0,0,0)
    flat=lambda a:tuple(x for p in a for x in p)
    weights=[Q((m*i+2)%13-6,3) for i in range(18)]
    # Symmetric rank-one plus nontrivial diagonal with both signs.
    B=lambda a,b:sum(w*x for w,x in zip(weights,a))*sum(w*y for w,y in zip(weights,b))+sum(w*x*y for w,x,y in zip(weights,a,b))
    assert B(flat(u),flat(u))-B(flat(z),flat(z))==-2*B(flat(z),d*6)+B(d*6,d*6)
    assert cubic([vmul(-1,a) for a in z],B)==-cubic(z,B)
print("PASS",len(PINS),"pins; 48 cube symmetries; 81 exact four-index contractions; 140 neutral polarization/parity fixtures")
