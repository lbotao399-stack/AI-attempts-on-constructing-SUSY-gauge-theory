#!/usr/bin/env python3
"""Exact Chebyshev scale, quaternion force/Stein algebra and rooted resolvent."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
import sympy as s

counts=Counter()
def ck(label, b):
    assert b, label
    counts[label]+=1

for a,b,c in product(range(1,9),range(10,19),range(9)):
    r=Q(a,b)
    y=Q(c-4,4)
    x=8*(1-y)
    rho=4*(1-r)**2/r
    sqrtprod=4*(1-r*r)/r
    ck('exact Poisson scale',rho+x==(4/r)*(1-2*r*y+r*r))
    ck('exact Poisson scale',sqrtprod**2==rho*(rho+16))
    T=[Q(1),y]
    for i in range(2,9):T.append(2*y*T[-1]-T[-2])
    for m in (2,4,8):
        series=1+2*sum(r**j*T[j] for j in range(1,m+1))
        ck('exact Poisson truncation',abs(series/sqrtprod-1/(rho+x))<=2*r**(m+1)/((1-r)*sqrtprod))

def mul(q,p):
    a,b,c,d=q;e,f,g,h=p
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):
    return (q[0],-q[1],-q[2],-q[3])
def dot(q,p):
    return sum(x*y for x,y in zip(q,p,strict=True))
def add(q,p):
    return tuple(x+y for x,y in zip(q,p,strict=True))
def sc(c,q):
    return tuple(c*x for x in q)
unit=(Q(1),Q(0),Q(0),Q(0))
qs=[unit,(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(15,17),0,0,Q(8,17))]
qs+=[mul(qs[1],qs[2]),mul(qs[2],qs[1]),mul(qs[3],qs[2])]
basis=[tuple(Q(j==k) for j in range(4)) for k in range(1,4)]
for q,n,p,axis in product(qs,qs,qs,basis):
    S=inv(p)
    X=sc(Q(1,2),mul(axis,q))
    c=sc(Q(1,2),mul(axis,S))
    ck('actual SU2 plane left-force sign',-mul(X,p)[0]==dot(q,c))
    z=dot(q,n)
    cp=dot(c,n)
    corth=add(c,sc(-cp,n))
    K=add(sc(z,corth),sc(-dot(q,corth),n))
    ck('exact killing and radial row',dot(K,q)==0)
    ck('exact killing and radial row',dot(K,n)==-dot(q,corth))
    V=add(n,sc(-z,q))
    ck('exact killing and radial row',dot(V,V)==1-z*z and dot(V,q)==0)
    ck('exact full-force alignment cancel',dot(n,mul(axis,n))==0)
x=s.Symbol('t',real=True)
w=s.sqrt(1-x*x)
ck('exact radial Haar Stein kernel',s.simplify(s.diff((1-x*x)*w/3,x)+x*w)==0)

def adj(q):
    a,b,c,d=q
    return s.Matrix([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
      [2*(c*b+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
      [2*(d*b-a*c),2*(d*c+a*b),a*a-b*b-c*c+d*d]])
def cross(a):
    _,b,c,d=a
    return s.Matrix([[0,-d,c],[d,0,-b],[-c,b,0]])
def positive3(M):
    return all(M.extract(sub,sub).det()>=0
               for n in [1,2,3] for sub in combinations(range(3),n))
# Actual unitary adjoint-hopping components on periodic rings. This
# checks the resolvent derivative and localized two-root bound, not
# four-dimensional asymptotic Fourier behavior.
for N,rho,tag in [(3,Q(1,4),0),(4,Q(2,5),2),(5,Q(1,3),5)]:
    T=s.zeros(3*N)
    S=s.zeros(N)
    vals=[]
    for e in range(N):
        A=adj(qs[(e+tag)%len(qs)]);vals.append(A)
        j=(e+1)%N
        T[3*e:3*e+3,3*j:3*j+3]=A
        S[e,j]=1
    H=(2+rho)*s.eye(3*N)-T-T.T
    R=H.inv()
    K=((2+rho)*s.eye(N)-S-S.T).inv()
    for x in range(N):
        ck('scalar rooted normalizer',sum(K[x,y] for y in range(N))==1/rho)
        for y in range(N):
            B=R[3*x:3*x+3,3*y:3*y+3]
            ck('actual adjoint rooted resolvent block',positive3(K[x,y]**2*s.eye(3)-B.T*B))
    for e in range(N):
        j=(e+1)%N
        for axis in basis:
            dp=s.zeros(3*N)
            dp[3*e:3*e+3,3*j:3*j+3]=cross(axis)*vals[e]
            h=-(dp+dp.T)
            g=-R*h*R
            ck('actual rooted inverse first variation',H*g+h*R==s.zeros(3*N))
            for y in range(N):
                b=g[3*e:3*e+3,3*y:3*y+3]
                r=K[e,e]*K[j,y]+K[e,j]*K[e,y]
                ck('actual rooted derivative two-kernel bound',positive3(r*r*s.eye(3)-b.T*b))
for label,val in counts.items():print(f'{label}: {val}')
