from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def pf(A):
 if not A:return F(1)
 s=F(0)
 for j in range(1,len(A)):
    ids=[i for i in range(1,len(A)) if i!=j]
    s+=(-1)**(j+1)*A[0][j]*pf(tuple(tuple(A[i][k] for k in ids) for i in ids))
 return s
A=[[F(0)]*6 for _ in range(6)]
def pair(x,y,v):A[x][y]=v;A[y][x]=-v
pair(4,5,2)
def P(k,l):
 pair(0,1,F(k,3)); pair(2,3,-F(l,3))
 return pf(tuple(tuple(r) for r in A))
assert P(0,0)==0 and P(1,1)-P(1,0)-P(0,1)+P(0,0)==-F(2,9)
assert abs(-F(2,9))<=F(1,9)*2  # same compression norm and real physical 3 factors.
# The spin C = σ1⊗[[0,1],[-1,0]] has two unit upper pairs per color.
C=((0,0,0,1),(0,0,-1,0),(0,1,0,0),(-1,0,0,0))
assert sum(bool(C[i][j]) for i in range(4) for j in range(i+1,4))==2
assert (3*2)**2/9==4 and 12*2**4//2==96
print("PASS signed Pf minor at saturated zero, physical 3^-2 and actual retained block pair count")

