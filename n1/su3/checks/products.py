"""Spin projection, signed contractions and overlapping subset cancellation."""
from itertools import product
from mixing import gamma, chi, C, planes, s

unit = s.eye(4)
blades = [gamma[i]*gamma[j] for i,j in planes]
for b, g in product(blades, gamma):
    assert C.inv()*(b*g).T*C == -(b*g).H
    assert (C.inv()*(b*g).T).rank() == 4
T = s.Matrix.hstack(*gamma)/2
P = s.eye(16)-T.H*T
assert P*P == P == P.H and P.rank() == 12
U = s.Matrix.vstack(*gamma)
assert sum((s.diag(b,b,b,b)*U*U.H*s.diag(b,b,b,b).H for b in blades),
            s.zeros(16)) == 8*P
# Identity covariance at m=1. Compute ordered signs independently of the trace.
A, K = C*chi, -C.inv()
cross = sum(A[i,j]*A[k,l]*(-K[i,k]*K[j,l]+K[i,l]*K[j,k])
            for i,j,k,l in product(range(4), repeat=4))/4
assert 8*cross == -16
# Möbius sum with each final R_F an independent symbol, including loops.
for n in range(9):
    z = [0]*(1 << n)
    for h in range(1 << n):
        f = h
        while True:
            z[f] += (-1)**((h^f).bit_count())
            if not f:
                break
            f = (f-1)&h
    assert z == [0]*((1 << n)-1)+[1]
print("products: 24 charge transposes, rank 12, octet coefficient -16, subsets through 8")
