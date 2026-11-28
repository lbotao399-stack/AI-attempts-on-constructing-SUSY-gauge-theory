from fractions import Fraction as F
from itertools import permutations,product
from math import prod
rots=[]
for p in permutations(range(3)):
    parity=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    for signs in product((-1,1),repeat=3):
        if prod(signs)*parity==1:
            rots.append(tuple(tuple(signs[i] if p[i]==j else 0 for j in range(3)) for i in range(3)))
assert len(rots)==24 and all(sum(R[i][j] for R in rots)==0 for i,j in product(range(3),repeat=2))
# One row has orthogonal color vectors on the two spin blocks.
B=((1,0,0),(0,2,0))
for s,t,i,j in product(range(2),range(2),range(3),range(3)):
    actual=F(sum(sum(B[s][c]*R[c][i] for c in range(3))*sum(B[t][c]*R[c][j] for c in range(3)) for R in rots),24)
    expected=F(sum(a*b for a,b in zip(B[s],B[t])),3) if i==j else 0
    assert actual==expected
print('24 exact color rotations; 36 coefficients; rank-1 row, spin Gram diag(1/3, 4/3)')
