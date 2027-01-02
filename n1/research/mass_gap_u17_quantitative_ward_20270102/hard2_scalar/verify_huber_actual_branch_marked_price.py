from fractions import Fraction as F
from random import Random
from itertools import product
from math import factorial
r=Random(914)
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def det2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def psd(v):return [[v[i]*v[j] for j in range(2)] for i in range(2)]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def diag(a,b):return [[a,F(0)],[F(0),b]]
def exp_lower(x,k=12):return sum(x**i/factorial(i) for i in range(k+1))
for _ in range(120):
    C=add(diag(F(1,8),F(1,8)),psd([F(r.randint(-3,3),16),F(r.randint(-3,3),16)]))
    A=add(diag(F(1,16),F(1,16)),psd([F(r.randint(-3,3),16),F(r.randint(-3,3),16)]))
    U=mm(C,A)
    K=max(sum(abs(x) for x in row) for row in C)
    # 2KA norm<=1/2, valid common PSD conjugation condition.
    assert 2*K*max(sum(abs(x) for x in row) for row in A)<=F(1,2)
    d=det2([[F(i==j)-2*U[i][j] for j in range(2)] for i in range(2)])
    assert d>0
    # Exact rational suffices to verify det^(-1) <= exp(4 Tr CA),
    # using a lower Taylor polynomial; not the analytic proof.
    assert 1/d <= exp_lower(4*tr(U))
for n in range(12):
    for K in [F(1,16),F(1),F(8)]:
        t=1/(4*(1+K)*(n+1))
        assert t+2*t*K*n <= F(3,4)
assert F(1,8)+F(1,8)+F(1,4)+F(1,2)==1
for _ in range(60):
    old=[(r.randrange(4),F(r.randrange(1,8))) for j in range(5)]
    src=[(r.randrange(4),F(r.randrange(1,8))) for j in range(5)]
    both={}
    for k,t in old+src:both[k]=max(t,both.get(k,F(0)))
    s=sum(t*t for t in both.values())
    assert s<=sum(t*t for k,t in old+src)
    for a,b in old+src:assert both[a]>=b
print('PASS 120 exact noncommuting rational determinant bounds, 36 polynomial margins, 60 true rare union and Holder checks')
for _ in range(100):
    y=F(r.randint(1,20),r.randint(1,7)); beta=F(r.randint(1,20),r.randint(1,7))
    theta=F(r.randint(1,8),100); c=F(r.randint(1,5))
    C=add(diag(F(1,4),F(1,5)),psd([F(r.randint(-3,3),16),F(r.randint(-3,3),16)]))
    A=add(diag(F(1,8),F(1,16)),psd([F(r.randint(-3,3),16),F(r.randint(-3,3),16)]))
    C0=[[y/beta*x for x in row] for row in C]
    M=[[theta*beta*c/(2*y)*x for x in row] for row in A]
    assert 2*tr(mm(C0,M)) == theta*c*tr(mm(C,A))
print('PASS 100 exact native y/β standardized covariance and physical Huber scale cancellations')
