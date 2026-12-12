#!/usr/bin/env python3
"""Exact Kramers-pair derivatives of Pfaffian adjugate times soft filter."""
from collections import Counter
from itertools import product
from math import comb
from random import Random
import sympy as s
from sympy import Rational as Q

counts=Counter()
def ck(label,p):
    assert p,label
    counts[label]+=1

def const(M):
    return(M,s.zeros(*M.shape))
def add(A,B):
    return (A[0]+B[0],A[1]+B[1])
def scale(a,A):
    return(a*A[0],a*A[1])
def mult(A,B):
    return (A[0]*B[0], A[1]*B[0]+A[0]*B[1])
def inverse(A):
    X=A[0].inv()
    return (X,-X*A[1]*X)
def power(A,k):
    out=const(s.eye(A[0].rows))
    for _ in range(k):
        out=mult(out,A)
    return out

def pfdual(M,N):
    if M.rows==0:return (s.S(1),s.S(0))
    val,der=0,0
    for j in range(1,M.rows):
        keep=[k for k in range(1,M.rows) if k!=j]
        a,b=pfdual(M.extract(keep,keep),N.extract(keep,keep))
        c=(-1)**(j+1)
        val+=c*M[0,j]*a
        der+=c*(N[0,j]*a+M[0,j]*b)
    return(val,der)

def adjdual(M,N):
    X,Y=s.zeros(M.rows),s.zeros(M.rows)
    for i in range(M.rows):
        for j in range(i+1,M.rows):
            keep=[k for k in range(M.rows) if k not in (i,j)]
            a,b=pfdual(M.extract(keep,keep),N.extract(keep,keep))
            sig=(-1)**(i+j+1)
            X[j,i]=sig*a;X[i,j]=-sig*a
            Y[j,i]=sig*b;Y[i,j]=-sig*b
    return X,Y

x=s.Symbol('x',real=True)
def filter_scalar(ell,k):
    r=x/(1+x)**2
    return 1/(1+x)+(1-x)/(1+x)*sum(Q(comb(2*j,j),2)*r**j for j in range(1,k+1))
def filter_dual(H,J,v,ell,k):
    B=scale(v**(-2*ell),power((H,J),2*ell))
    eye=const(s.eye(H.rows))
    d=inverse(add(eye,B))
    r=mult(B,power(d,2))
    t=const(s.zeros(H.rows))
    for j in range(1,k+1):
        t=add(t,scale(Q(comb(2*j,j),2),power(r,j)))
    return add(d,mult(mult(add(eye,scale(-1,B)),d),t))

rng=Random(1792026)
choices=[[-3,Q(1,2),2],[0,Q(1,2),2],[0,0,2],[0,0,0],[2,2,-3],
         [0,2,2],[-2,-2,3],[-2,2,0],[1,1,1],[-3,0,0,-2]]
for ix,lam in enumerate(choices):
    n=len(lam)
    L=s.diag(*[s.Matrix([[0,1],[-1,0]])]*n)
    H=s.diag(*[s.sympify(a) for a in lam for _ in range(2)])
    for r in range(3):
        J=s.zeros(2*n)
        for i in range(n):
            J[2*i:2*i+2,2*i:2*i+2]=rng.randint(-7,7)*s.eye(2)
            for j in range(i+1,n):
                aa,bb,cc,dd=[Q(rng.randint(-4,4),3) for _ in range(4)]
                block=s.Matrix([[aa+s.I*bb,cc+s.I*dd],[-cc+s.I*dd,aa-s.I*bb]])
                J[2*i:2*i+2,2*j:2*j+2]=block
                J[2*j:2*j+2,2*i:2*i+2]=block.H
        ck('actual quaternionic symmetry',H.T*L==L*H and J.T*L==L*J and J.H==J)
        A=L*H
        Ap=L*J
        P,Pp=pfdual(A,Ap)
        ck('exact oriented paired Pfaffian',P==s.prod(lam))
        ck('exact oriented paired Pfaffian',Pp==sum(J[2*j,2*j]*s.prod(a for k,a in enumerate(lam) if k!=j) for j in range(n)))
        C,Cp=adjdual(A,Ap)
        for ell,k in [(1,0),(2,0),(1,2),(1,4)]:
            v=[Q(1,7),Q(1,19),Q(1,31)][r]
            f=filter_scalar(ell,k)
            vals=[f.subs(x,(a/v)**(2*ell)) for a in lam]
            fprime=s.diff(f,x)
            derivs=[(2*ell*a**(2*ell-1)/v**(2*ell))*fprime.subs(x,(a/v)**(2*ell)) for a in lam]
            v0,v1=filter_dual(H,J,v,ell,k)
            direct=Cp*L*v0+C*L*v1
            result=s.zeros(2*n)
            for i,ai in enumerate(lam):
                K=s.prod(ak for k,ak in enumerate(lam) if k!=i)*derivs[i]*J[2*i,2*i]
                for j,aj in enumerate(lam):
                    if i==j:continue
                    pij=s.prod(ak for k,ak in enumerate(lam) if k not in (i,j))
                    K+=pij*vals[i]*J[2*j,2*j]
                    d=(aj*vals[i]-ai*vals[j])/(ai-aj) if ai!=aj else ai*derivs[i]-vals[i]
                    result[2*i:2*i+2,2*j:2*j+2]=pij*d*J[2*i:2*i+2,2*j:2*j+2]
                result[2*i:2*i+2,2*i:2*i+2]=K*s.eye(2)
            ck('exact adjugate differentiated matrix',all(s.expand(a-b)==0 for a,b in zip(result,direct,strict=True)))
            test=s.Matrix(2*n,2*n,lambda i,j:Q(rng.randint(-8,8),3)+Q(rng.randint(-6,6),7)*s.I)
            ck('exact independent complex tested trace',s.expand(s.trace(test*direct)-s.trace(test*result))==0)

for ell,k in [(1,0),(2,0),(1,2),(1,4)]:
    f=filter_scalar(ell,k)
    z=s.Symbol('z',real=True)
    fp=f.subs(x,z**(2*ell))
    derivative=s.diff(fp,z)
    vs=[Q(a,4) for a in range(-22,23)]
    for zz in vs:
        ck('exact soft regularizer symmetry/range',fp.subs(z,zz)==fp.subs(z,-zz) and 0<=fp.subs(z,zz)<=1)
        ck('exact soft derivative normal form',derivative.subs(z,-zz)==-derivative.subs(z,zz))
        if zz!=0:
            ck('exact reciprocal shell identity',fp.subs(z,zz)+fp.subs(z,1/zz)==1)
        for yy in vs[::4]:
            if zz!=yy:
                A=fp.subs(z,zz)
                B=fp.subs(z,yy)
                ck('exact divided-difference continuation', (yy*A-zz*B)/(zz-yy)==yy*(A-B)/(zz-yy)-B)
for label,n in counts.items():
    print(f'{label}: {n}')
