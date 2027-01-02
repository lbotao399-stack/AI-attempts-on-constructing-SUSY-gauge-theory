"""Exact finite diagnostics for original endpoint and Gaussian normalization identities."""
from itertools import product
from fractions import Fraction as F
from math import isqrt

def sqrt_rat(x):
    assert x>=0
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)
def chain(A,E,i,j,ls):
    out=F(1)
    for x in ls:
        out*= -E[i][x]; i=x
    return out*A[i][j]
def rowcap(M):
    return max(sum(abs(x) for x in row) for row in M)
def colcap(M):
    return rowcap(list(zip(*M)))
def eye(n):
    return tuple(tuple(F(i==j) for j in range(n)) for i in range(n))
def matmul(A,B):
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def scalar(s,A):
    return tuple(tuple(s*x for x in row) for row in A)

count=0
for seed in range(18):
    N=3
    E0=tuple(tuple(F(((31*seed+7*i+5*j)%4)+1,64) for j in range(N)) for i in range(N))
    G0=tuple(tuple(F(((13*seed+11*i+23*j)%5)+1,8) for j in range(N)) for i in range(N))
    E=tuple(tuple((-1)**(i+j+seed)*x*x for j,x in enumerate(row)) for i,row in enumerate(E0))
    A=tuple(tuple((-1)**(i+j)*x*x for j,x in enumerate(row)) for i,row in enumerate(G0))
    p=max(rowcap(E0),colcap(E0)); q=max(rowcap(G0),colcap(G0))
    assert p < 1
    for root in range(N):
        total=F(0); c=F(3,2)
        for n in range(1,6):
            nsum=F(0)
            for i,j in product(range(N),repeat=2):
                for ls in product(range(N),repeat=n):
                    price=c*sqrt_rat(abs(chain(A,E,i,j,ls)))
                    # exact membership, collision allowed but counted once
                    if root in (i,j): nsum += price
                    count+=1
            assert nsum <= 2*c*q*p**n
            total += nsum
        assert total <= 2*c*q*p/(1-p)
# exact covariance scaling with nontrivial principal selected covariance
C=((F(2),F(1,3)),(F(1,3),F(3)))
det=C[0][0]*C[1][1]-C[0][1]**2
CI=((C[1][1]/det,-C[0][1]/det),(-C[1][0]/det,C[0][0]/det))
for y,beta in product(map(F,[1,2,5,13]),map(F,[1,3,8,20])):
    Q=scalar(1/y,CI); C0=scalar(y/beta,C)
    assert matmul(scalar(beta,Q),C0)==eye(2)
print(f"PASS {count} exact original ordered prices/endpoints; 16 covariance scale identities")
