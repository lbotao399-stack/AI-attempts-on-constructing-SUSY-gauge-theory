"""Exact rational tests of Wilson degree ratios and the canonical collar."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import factorial

@lru_cache(None)
def bessel_interval(n, beta):
    x = Q(beta, 2)
    y = x*x
    term = x**n/factorial(n)
    value = term
    end = 100
    for k in range(1, end+1):
        term *= y/(k*(n+k))
        value += term
    q = y/((end+1)*(n+end+1))
    assert 0 < q < 1
    return value, value + term*q/(1-q)

count = 0
for beta, degree in product((4, 6, 9, 16, 32, 64), range(110)):
    n = degree+1
    p, P = bessel_interval(n,beta)
    q, Qup = bessel_interval(n+2,beta)
    low, high = p/Qup, P/q
    assert low >= 1+ Q(2*(n+1),beta)
    assert high <= 1+Q(2*(n+1),beta)+Q(4*(n+1)*(n+2),beta**2)
    # A rigorous rational lower bound on h_degree from log(1+x)>=x/(1+x).
    h_down = sum((Q(2*(m+1),beta+2*(m+1))
                  for m in range(1+degree%2,n,2)), Q(0))
    assert h_down >= Q(1,16)*min(Q(degree*degree,beta),Q(degree)) if degree>=2 else h_down==0
    assert Q((degree+1)**2,beta) <= 16*(1+h_down)**2
    # Square the relative factor, sqrt(r)-1/sqrt(r); it is monotone for r>=1.
    assert high+1/high-2 <= 144*Q((degree+1)**2,beta**2)
    count += 5

def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):
    return sum(a[i][i] for i in range(len(a)))
def pow_(a,n):
    b = [[Q(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        b=mul(b,a)
    return b
def transpose(a):
    return list(map(list,zip(*a)))
def sub(a,b):
    return [[x-y for x,y in zip(u,v)] for u,v in zip(a,b)]
def diag(*d):
    return [[x if i==j else Q(0) for j in range(len(d))] for i,x in enumerate(d)]

for x,y in product(range(1,5),range(1,6)):
    M=[[Q(5),Q(1),Q(-1)], [Q(1), Q(4), Q(1)], [Q(-1),Q(1),Q(3)]]
    Khalf=diag(Q(1),Q(1,x+1),Q(1,y+2))
    Kih=diag(Q(1),Q(x+1),Q(y+2))
    K=pow_(Khalf,2)
    A=mul(M,Khalf)
    X=mul(transpose(A),A)
    T=mul(A,transpose(A))
    P=diag(Q(0),Q(1),Q(1))
    C=[[Q(0),Q(1),Q(-2)], [Q(1),Q(0),Q(1)], [Q(-2),Q(1),Q(3)]]
    D=sub(mul(K,C),mul(C,K))
    R=mul(mul(Kih,D),Kih)
    for j in range(4):
        N=2*j+1
        E=mul(mul(P,transpose(A)),pow_(T,j))
        assert tr(mul(transpose(E),E)) == tr(mul(P,pow_(X,N)))
        assert tr(pow_(X,N)) == tr(pow_(T,N)) > 0
        L=mul(mul(mul(mul(pow_(T,j),M),D),M),pow_(T,j))
        assert L == mul(mul(mul(mul(pow_(T,j),A),R),transpose(A)),pow_(T,j))
        count += 3

print(f"{count} exact Wilson ratio, coercivity and canonical collar checks passed")
