# Finite multicoefficient exact integration (discrete positive diagnostic),
# one probability and triangle, no factor #outputs.
from fractions import Fraction as F
from itertools import product
for n in range(1,12):
    for d in range(1,9):
        p=[F(1,n)]*n
        w=[[F((i*3+j*5)%11-5,7) for j in range(d)] for i in range(n)]
        scalar=[F((i%5)-2,3) for i in range(n)]
        total=sum(abs(sum(p[i]*scalar[i]*w[i][j] for i in range(n))) for j in range(d))
        direct=sum(p[i]*abs(scalar[i])*sum(abs(x) for x in w[i]) for i in range(n))
        cap=max(sum(abs(x) for x in row) for row in w)
        assert total<=direct<=cap*sum(p[i]*abs(scalar[i]) for i in range(n))
# Direct rooted tree induction on overlapping finite supports (numeric
# diagnostic for exp majorant; exact support geometry and bound).
import math
sets=[{0,1},{1,2},{2,3},{3,4},{0,4},{2}]
a=[.001,.002,.0015,.001,.002,.001]
theta=.1
eps=max(sum(a[i]*math.exp(2*theta*len(S)) for i,S in enumerate(sets) if x in S) for x in range(5))
assert eps<theta
T=a[:]
for k in range(20):
    T=[a[i]*math.exp(sum(T[j] for j,Q in enumerate(sets) if S&Q)) for i,S in enumerate(sets)]
    assert all(T[i]<=a[i]*math.exp(theta*len(S))+1e-12 for i,S in enumerate(sets))
assert max(sum(T[i] for i,S in enumerate(sets) if x in S) for x in range(5))<=eps
print("PASS: 88 exact all-output integral comparisons, finite rooted tree recursion diagnostic")
