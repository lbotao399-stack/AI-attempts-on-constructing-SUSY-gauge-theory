"""Exact rational six-row triangle checks (no native certification)."""
from fractions import Fraction as F
from random import Random
r=Random(20270102)
def mat(n,m):return [[F(r.randrange(-10,11),6) for j in range(m)]for i in range(n)]
def mv(A,x):return [sum(a*b for a,b in zip(row,x))for row in A]
def absv(A,x):return [sum(abs(a)*b for a,b in zip(row,x))for row in A]
def T(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(a*b for a,b in zip(row,col))for col in zip(*B)]for row in A]
for _ in range(1000):
    m=6;n=9;k=4
    M=mat(n,m);N=mat(k,m); ep=mat(1,m)[0];e=mat(1,n)[0]
    emax=[abs(v)+F(r.randrange(3),7) for v in e]
    q=mv(M,ep);Q=absv(M,list(map(abs,ep))); t=mv(T(M),e);Tb=absv(T(M),emax)
    assert abs(sum(q[i]*e[i]-q[i]**2/2 for i in range(6)))<=sum(Q[i]*emax[i]+Q[i]**2/2 for i in range(6))
    assert abs(sum(ep[j]*(t[j]-ep[j]) for j in range(m)))<=sum(abs(ep[j])*(Tb[j]+abs(ep[j])) for j in range(m))
    d1=mm(T(M),M);d2=mm(T(N),N);D=[[F(int(i==j))-d1[i][j]-d2[i][j] for j in range(m)]for i in range(m)]
    assert abs(sum(a*b for a,b in zip(ep,mv(D,ep)))/2)<=sum(a*b for a,b in zip(map(abs,ep),absv(D,list(map(abs,ep)))))/2
    assert all(abs(x)<=y for x,y in zip(mv(N,ep),absv(N,list(map(abs,ep)))))
print('PASS 1000 exact rational literal six-row triangle bounds')
