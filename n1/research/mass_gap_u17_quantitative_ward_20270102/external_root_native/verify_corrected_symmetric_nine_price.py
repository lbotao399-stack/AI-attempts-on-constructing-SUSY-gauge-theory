"""Exact normalized signed/Hermitian/reality label mass tests.
No assumption of physical spin matrices or free history covariance from these tests.
"""
from fractions import Fraction as F
from random import Random
from itertools import permutations,product
r=Random(20270102)
ch=list(product(permutations(range(4)),product((-1,1),repeat=4)))
assert len(ch)==384
for _ in range(20):
    # complete primitive raw/flat price on each actual spin endpoint
    M=[[r.randrange(0,8) for j in range(4)] for i in range(4)]
    B=max([sum(row) for row in M]+[sum(M[i][j] for i in range(4)) for j in range(4)])
    # include two actual spin endpoint labels in positive sum; one normalized H
    A=[[0 for j in range(4)] for i in range(4)]
    for perm,sgn in ch:
      L=[[r.randrange(-3,4) for a in range(4)] for i in range(4)]
      R=[[r.randrange(-3,4) for b in range(4)] for j in range(4)]
      for i in range(4):
       for j in range(4):
        A[i][j]+=sum(abs(L[i][a])*M[perm[a]][perm[b]]*abs(R[j][b]) for a in range(4) for b in range(4))
    A=[[F(v,9*384) for v in row] for row in A]
    assert all(sum(row)<=16*B for row in A)
    assert all(sum(A[i][j] for i in range(4))<=16*B for j in range(4))
    H=[[(A[i][j]+A[j][i])/2 for j in range(4)] for i in range(4)]
    # reality branch worst-case all endpoint entries modulus 1
    I=[[sum(H[a][b] for a in range(4) for b in range(4)) for j in range(4)] for i in range(4)]
    Q=[[(H[i][j]+I[i][j])/2 for j in range(4)] for i in range(4)]
    assert all(sum(row)<=136*B for row in Q)
    assert all(sum(Q[i][j] for i in range(4))<=136*B for j in range(4))
    # paired raw-flat factor: keep same channel scale, no cancellation between h
    q=F(r.randrange(-8,9),13); raw=F(r.randrange(-9,10),11); flat=F(r.randrange(-9,10),11)
    assert abs(q*raw-q*flat)==abs(q)*abs(raw-flat)
print("PASS 20 exact 384-channel endpoint labelled masses and same-channel paired differences")
