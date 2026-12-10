#!/usr/bin/env python3
"""Independent finite tensor/Fock algebra regression for R113.
Toy positive operator, NOT Wilson probabilities or a numerical physical estimate.
"""
from itertools import product
from fractions import Fraction as F
import sympy as s

def kron(*xs):
    return s.kronecker_product(*xs)
def tr(a):
    return s.trace(a)
def comm(a,b):
    return a*b-b*a
def make_diag_mark(fn):
    return s.diag(*(fn(*bits) for bits in product(range(2), repeat=3) for _ in range(2)))
half=[s.Matrix([[2,1],[1,2]]), s.Matrix([[3,1],[1,2]]), s.Matrix([[4,1],[1,3]])]
Khalf=kron(*half,s.eye(2))
K=Khalf**2
# Gauge-diagonal but nontrivial finite Fock factor at each configuration.
M=s.diag(*(s.Matrix([[2+a+b,1+c],[1+c,4+a+c]]) for a,b,c in product(range(2),repeat=3)))
assert M.det()>0
Y=M*Khalf
T=Y*Y.T
X=Y.T*Y
Kih=Khalf.inv()
f0=make_diag_mark(lambda a,b,c: 2*a*b+a-1)
f1=make_diag_mark(lambda a,b,c: 1-3*b)
f2=make_diag_mark(lambda a,b,c: c+1)
fs=[f0,f1,f2]
As=[Kih*g*Khalf for g in fs]
Bs=[(a+a.T)/2 for a in As]
Cs=[(a-a.T)/2 for a in As]
assert all(comm(f,M)==s.zeros(T.rows) for f in fs)
assert comm(Bs[0],Cs[2])==s.zeros(T.rows)
assert comm(Bs[2],Cs[0])==s.zeros(T.rows)
N=4
Z=tr(T**N)
assert tr(X**N)==Z and Z>0
checks=0
for phi in [(1,2,-3),(2,-1,4),(-1,2,1),(1,0,-1)]:
    f=sum((v*g for v,g in zip(phi,fs)),s.zeros(T.rows))
    A=Kih*f*Khalf; B=(A+A.T)/2; C=(A-A.T)/2
    R=Kih*comm(f,comm(f,K))*Kih
    assert R==A*A+A.T*A.T-2*A*A.T==4*C*C+2*comm(B,C)
    assert comm(f,comm(f,T))==M*comm(f,comm(f,K))*M
    avg=lambda a: tr(X**N*a)/Z
    assert avg(R)==tr(T**(N-1)*comm(f,comm(f,T)))/Z
    m=tr(T**N*f)/Z
    fc=f-m*s.eye(T.rows)
    c=[tr(T**(N-t)*fc*T**t*fc)/Z for t in range(N)]
    assert c[1]==c[3]
    d=c[0]-c[1]
    assert 2*d==avg(R)>=0
    assert avg(4*C*C)<=0
    L=2*sum(phi[x]*phi[y]*avg(comm(Bs[x],Cs[y])) for x in range(3) for y in range(3) if (x,y) not in [(0,2),(2,0),(1,2),(2,1)])
    assert L==2*avg(comm(B,C))>=avg(R)
    assert 0<=c[0]-c[2]<=4*d
    assert 0<=c[0]-c[1]+c[2]-c[3]<=4*d
    checks+=1
# Independent exact real paired-arc hard-grid identity at roots of unity.
ratio=0
for n in [4,6,8,10,12,14]:
    # Nyquist, always hard; explicitly retain q=0 and q=1.
    for q in [F(0),F(1,11),F(1,2),F(9,10),F(99,100),F(1)]:
        lhs=sum((-1)**t*(q**t+q**(n-t)) for t in range(n))
        rhs=(1-q**n)*(1-q*q)/(1+2*q+q*q)
        d=(1-q)*(1-q**(n-1))
        assert lhs==rhs and 0<=rhs<=4*d
        ratio+=1
print(f"PASS: {checks} exact 3-link plus finite-Fock relative commutator/thermal/overlap fixtures; {ratio} hard-clock paired-arc endpoint checks")
