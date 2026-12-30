#!/usr/bin/env python3
"""Native Gaussian-integer six-bilinear canonical reflection table.
Reads exact actual C/gamma constants from accepted contact reflection checker."""
import runpy,sys
from itertools import combinations
from pathlib import Path
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("U04-actual-contact-reflection-exact-GaussianInt-regression.py")
p=runpy.run_path(str(base))
C=p["C"]; gammas=p["gammas"]; mul=p["mul"]; add=p["add"]; neg=p["neg"]; total=p["total"]; Z=p["Z"]; O=p["O"];N=p["N"]
pairs=list(combinations(range(4),2))
expected=[[-6,-2,4,3,-5,-1],[-6,2,4,3,5,-1],[-6,-5,-3,-4,-2,-1],[-6,-5,3,4,-2,-1]]
d=[mul((3,0),neg(C[a][b])) for a,b in pairs]
assert d==[(3,0),Z,Z,Z,Z,(-3,0)]
checks=0
for mu,g in enumerate(gammas):
    T=[[total(mul(C[a][c],g[c][b]) for c in range(4))for b in range(4)]for a in range(4)]
    R=[[add(mul(T[b][c],T[a][e]),neg(mul(T[b][e],T[a][c]))) for a,b in pairs]for c,e in pairs]
    for i in range(6):
        for j in range(6):
            ex=expected[mu][j]; assert R[i][j]==((1 if ex>0 else -1,0) if i+1==abs(ex) else Z);checks+=1
            assert total(mul(R[i][a],R[a][j]) for a in range(6))==(O if i==j else Z);checks+=1
        assert total(mul(d[a],R[a][i]) for a in range(6))==d[i];checks+=1
print("PASS",checks,"exact canonical weight-three reflection matrix/contact entries")
