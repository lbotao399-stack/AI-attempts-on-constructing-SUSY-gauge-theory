#!/usr/bin/env python3
"""Exact integer six-mode Clifford replay; charges are recorded divided by i."""
import numpy as np
from itertools import permutations

D=64
c=[]
for k in range(6):
    x=np.zeros((D,D),dtype=np.int64)
    for m in range(D):
        if (m>>k)&1:
            x[m^(1<<k),m]=(-1)**((m & ((1<<k)-1)).bit_count())
    c.append(x)
I=np.eye(D,dtype=np.int64)
Z=np.zeros_like(I)
checks=0
for j in range(6):
    for k in range(6):
        assert np.array_equal(c[j]@c[k].T+c[k].T@c[j],I if j==k else Z)
        checks+=1

eps={}
for a,b,k in permutations(range(3)):
    eps[a,b,k]=(-1)**sum(x>y for i,x in enumerate((a,b,k)) for y in (a,b,k)[i+1:])
qspin=[[sum((-eps.get((a,b,k),0)*(c[3*s+b].T@c[3*s+k])
            for b in range(3) for k in range(3)),Z.copy())
        for a in range(3)] for s in range(2)]
q=[qspin[0][a]+qspin[1][a] for a in range(3)]
r2=sum((-x@x for x in q),Z.copy())
d=[sum((c[3*s+a]@q[a] for a in range(3)),Z.copy()) for s in range(2)]
ct=Z.copy()
for s,o in enumerate(d):
    assert np.array_equal(o,sum((q[a]@c[3*s+a] for a in range(3)),Z.copy()))
    g=o@o.T+o.T@o
    assert np.array_equal(g,r2-sum((qspin[s][a]@q[a] for a in range(3)),Z.copy()))
    ct+=g
    checks+=2
assert np.array_equal(ct,3*r2)
assert d[0][4,3]==2
assert np.array_equal(r2@(r2-2*I)@(r2-6*I),Z)
checks+=3
print(f"PASS: {checks} exact local G1 Gauss-charge and six-mode CAR checks")
