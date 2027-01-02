"""Exact finite algebra checks for the unchanged Gaussian pre-price.
Diagnostic synthetic covariances only, not an actual occupied source replay.
"""
from fractions import Fraction as Q
from random import Random
from math import prod, factorial

def det(M):
    A=[list(r) for r in M]; n=len(A); ans=Q(1)
    for j in range(n):
        p=next((i for i in range(j,n) if A[i][j]),None)
        if p is None: return Q(0)
        if p!=j: A[j],A[p]=A[p],A[j]; ans=-ans
        v=A[j][j]; ans*=v
        for i in range(j+1,n):
            b=A[i][j]/v
            for k in range(j+1,n): A[i][k]-=b*A[j][k]
    return ans

rng=Random(801)
assert sum(map(lambda k:Q(1,k),(8,8,4,2)))==1
for _ in range(150):
    n=rng.randrange(1,8)
    B=[[Q(rng.randrange(-5,6),40*n) for j in range(n)] for i in range(n)]
    C=[[Q(i==j,2)+sum(B[i][k]*B[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    K=max(sum(abs(x) for x in r) for r in C)
    x=[Q(rng.randrange(1,6),2048*n) for _ in range(n)]
    ends=[(rng.randrange(n),rng.randrange(n)) for _ in x]
    a=[sum(xg*endsg.count(i) for xg,endsg in zip(x,ends)) for i in range(n)]
    assert 32*K*max(a)<=Q(1,2)
    assert sum(a)==2*sum(x)
    X=[[32*C[i][j]*a[j] for j in range(n)] for i in range(n)]
    # det(I-X) can be evaluated in nonsymmetric coordinates; it equals
    # the determinant in symmetric C^{1/2}D C^{1/2} coordinates.
    D=det([[Q(i==j)-X[i][j] for j in range(n)] for i in range(n)])
    tr=sum(X[i][i] for i in range(n))
    assert D>0 and tr<=64*K*sum(x)
    # For spectrum in [0,1/2], product (1-lambda)^-1 <= exp(2Tr).
    # Lower-bound exponential with rational Taylor polynomial.
    assert Q(1,D) <= sum((2*tr)**k/Q(factorial(k)) for k in range(8))
print('PASS 150 exact rational shared-covariance L8 determinant checks')
print('PASS exact Holder 8,8,4,2 reciprocal sum and endpoint bookkeeping')
