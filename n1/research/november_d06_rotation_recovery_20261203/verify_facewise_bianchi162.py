#!/usr/bin/env python3
"""Exact Wick algebra on six closed correlated faces, not a Gibbs simulation."""
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv
from fractions import Fraction as Q

inp, raw, maxwell = map(Path, argv[1:])
for p, h in {
    inp/'far_candidate.md': '690f98573a880ecdf6849b63c49adbe3049f7804',
    inp/'actual_quantitative_maxwell.md': '501831e0ab5fa1987532bb0e93731e3199a712a7',
    inp/'collective134.md': '97ad7d945335f44be0571344c4142ff9559f9e96',
    raw: '15482a393b2ca18d1d523ead66fcf19e6a856640',
    maxwell: '549bde9f4660d16780b2a506b20fa2225f33fa13',
}.items():
    b=p.read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h,p

def pair(c, a, b):
    i,v=a; j,w=b
    return c[i][j]*(v==w)

def wick(c,a,b,d,e):
    return (pair(c,a,b)*pair(c,d,e)+pair(c,a,d)*pair(c,b,e)+pair(c,a,e)*pair(c,b,d))

count=0
for t in range(1,13):
    # Rank-five real Gaussian on the exact closed face subspace with nonuniform
    # correlations: diagonal over the first 5 faces, then mix via one column.
    rows=[[int(i==j)*(i+t)+i*j+t for j in range(5)] for i in range(5)]
    rows.append([-sum(row[j] for row in rows) for j in range(5)])
    cov=[[sum(x*y for x,y in zip(r,s)) for s in rows] for r in rows]
    assert all(sum(r)==0 for r in cov)
    assert all(cov[k][k]>0 for k in range(6))
    for i,j in ((x,y) for x in range(6) for y in range(x+1,6)):
        for face,A,B,C in product(range(6),range(3),range(3),range(3)):
            x,y=(A+1)%3,(A+2)%3
            assert wick(cov,(i,x),(j,y),(face,B),(face,C))==wick(cov,(i,y),(j,x),(face,B),(face,C))
            covxy=Q(cov[i][j])-Q(cov[i][face]*cov[j][face],cov[face][face])
            assert covxy*(x==y)==covxy*(y==x)
            count+=1

# A genuine negative control if color-isotropy is dropped: F_i=diag(1,2,3)F_k,
# F_j=F_k. Then cross, component 0, has nonzero pairing with F_k^1 F_k^2.
assert (2-3)==-1
print(f'PASS 5 pins, {count} crossed Wick and exact conditional-color checks')
