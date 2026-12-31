"""Finite exact algebra checks, not a physical source/measure simulation."""
from fractions import Fraction as F
from math import factorial, comb
import random
rng = random.Random(143208)
def inv(A):
    n=len(A)
    B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if B[k][i])
        B[i],B[k]=B[k],B[i]
        z=B[i][i]; B[i]=[x/z for x in B[i]]
        for j in range(n):
            if j!=i:
                z=B[j][i]; B[j]=[a-z*b for a,b in zip(B[j],B[i])]
    return [b[n:] for b in B]
def mv(A,v):
    return [sum(a*b for a,b in zip(row,v)) for row in A]
def evalp(c,x):
    return sum(a*x**i for i,a in enumerate(c))
cnt=0; errcnt=0; shiftcnt=0
for K in range(3,10):
    ns=[F(2*j,K-1)-1 for j in range(K)]
    W=inv([[z**i for i in range(K)] for z in ns])
    for _ in range(120):
        m=F(1,rng.randint(2,40)); M=F(rng.randint(1,8))
        c=[F(rng.randint(-7,7),rng.randint(1,9)) for _ in range(K)]
        v=[evalp(c,m*z) for z in ns]
        got=mv(W,v)
        assert got==[a*m**i for i,a in enumerate(c)]
        cnt+=1
        rs=[F(rng.randint(-10,10),10)*M*abs(m*z)**K/factorial(K) for z in ns]
        sampled=[a+b for a,b in zip(v,rs)]
        E=max(map(abs,sampled))
        for k,d in enumerate(c):
            assert abs(d) <= sum(map(abs,W[k]))*(E+M*m**K/factorial(K))/m**k
            errcnt+=1
        b=m*F(rng.randint(-10,10),5)
        # derivatives of shifted polynomial with exact binomial coefficient
        shifted=[sum(comb(i,k)*c[i]*b**(i-k) for i in range(k,K)) for k in range(K)]
        for j in range(K):
            xx=F(j,8)
            assert evalp(shifted,xx)==evalp(c,b+xx)
            shiftcnt+=1
# Samples with flat small ball, large (subpower modeled constant) extension.
# Exact bound with actual monomial rates, all coefficients on probe m.
ratecnt=0
for r in range(9):
    K=max(r+1,3)
    for _ in range(120):
        eps=F(1,rng.randint(2,30)); m=eps*F(rng.randint(1,7),3)
        P=eps*F(rng.randint(1,7),3)
        D=eps*F(rng.randint(1,7),3); E=eps**2*F(rng.randint(1,7))
        M=F(rng.randint(1,7)); k=r
        valsum=E/m**k*sum((P/m)**l for l in range(K-k))
        rem=M*(sum(m**(K-k-l)*P**l for l in range(K-k))+P**(K-k))
        assert (valsum+rem)*D**k/eps**2 == (E/eps**2)*(D/m)**k*sum((P/m)**l for l in range(K-k)) + M*eps**(K-2)*(D/eps)**k*(sum((m/eps)**(K-k-l)*(P/eps)**l for l in range(K-k))+(P/eps)**(K-k))
        ratecnt+=1
print("exact finite Vandermonde",cnt,"noise coefficient bounds",errcnt,"shift identities",shiftcnt,"rate factorizations",ratecnt)
