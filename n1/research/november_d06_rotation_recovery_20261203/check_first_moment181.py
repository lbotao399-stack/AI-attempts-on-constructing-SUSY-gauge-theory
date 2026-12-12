#!/usr/bin/env python3
"""Exact rooted SU(2) Haar divergence jets and Gaussian quadratic cumulants."""
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from random import Random

class Jet:
    def __init__(self,x=0,one=0,two=0):
        self.a=(F(x),F(one),F(two)) if not isinstance(x,Jet) else x.a
    @staticmethod
    def asj(x): return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,b):
        return Jet(*(x+y for x,y in zip(self.a,Jet.asj(b).a,strict=True)))
    __radd__=__add__
    def __neg__(self): return Jet(*(-x for x in self.a))
    def __sub__(self,b): return self+-Jet.asj(b)
    def __rsub__(self,b): return Jet.asj(b)+-self
    def __mul__(self,b):
        q=Jet.asj(b).a
        return Jet(*(sum(self.a[j]*q[i-j] for j in range(i+1)) for i in range(3)))
    __rmul__=__mul__
    def __eq__(self,b):return self.a==Jet.asj(b).a

one=tuple(map(Jet,(1,0,0,0)))
zero=tuple(map(Jet,(0,0,0,0)))
axes=[tuple(F(i==j,2) for i in range(4)) for j in (1,2,3)]
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def sc(c,a):return tuple(c*x for x in a)
def con(x):return (x[0],-x[1],-x[2],-x[3])
def mul(q,p):
    a,b,c,d=q;e,f,g,h=p
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def comm(a,b):return sub(mul(a,b),mul(b,a))
def dot(a,b):return sum(x*y for x,y in zip(a[1:],b[1:],strict=True))*4
def mm(a,b):return(mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1])))
def Ad(a,b):return mm(mm(a,b),(con(a[0]),con(a[1])))
def dcomm(a,b):return(comm(a[0],b[0]),add(comm(a[1],b[0]),comm(a[0],b[1])))

N=7
origin=(0,0,0,0)
def hop(x,k):
    y=list(x);j=abs(k)-1
    y[j]=(y[j]+(1 if k>0 else -1))%N
    return tuple(y)

def test_fixture(tag,g,h,A,B):
    def base(x,d):
        n=(sum((i+1)*r for i,r in enumerate(x))+3*d+tag+sum(x)**2)%9
        if n%4==0:return one
        a=[Jet(1,0,-2),Jet(),Jet(),Jet()]
        a[1+n%3]=Jet(0,(-1)**n*2)
        return tuple(a)
    def path(start,steps,T):
        q=(one,zero);x=start
        for k in steps:
            d=abs(k)-1; y=hop(x,k)
            root=x if k>0 else y
            u=base(root,d)
            v=mul(T,u) if (root,d)==(origin,0) else zero
            q=mm(q,(u,v) if k>0 else (con(u),con(v)))
            x=y
        return q,x
    def face(g,walk,T):
        tr,b=path(origin,g,T)
        u,end=path(b,walk,T)
        assert end==b
        return Ad(tr,tuple(sc(F(1,8),sub(x,con(x))) for x in u))
    div=sum(dot(T,dcomm(face(g,A,T),face(h,B,T))[1]) for T in axes)
    assert div.a[:2]==(0,0)
    return div.a[2]

paths=[(),(2,),(-2,),(-1,2),(2,-1,-2),(3,2,-3),(1,2,-1)]
faces=[(1,2,-1,-2),(-1,2,1,-2),(2,-1,-2,1),(-2,1,2,-1),
       (1,3,-1,-3),(-1,-3,1,3),(2,3,-2,-3)]
n=nonzero=0
for k in range(384):
    v=test_fixture(k,paths[k%7],paths[(5*k+1)%7],
                   faces[(k//7)%7],faces[(3*k+k//7+1)%7])
    n+=1;nonzero+=bool(v)
assert nonzero>0

def gauss_examples():
    rng=Random(181204)
    def tr(A):return sum(A[i][i] for i in range(len(A)))
    def mat(A,B):
        d=len(A);return [[sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    for k in range(54):
        n=2+(k%3); rank=1+(k%n)
        L=[[F(rng.randrange(-3,4),2) for _ in range(rank)] for _ in range(n)]
        K=[[sum(L[i][s]*L[j][s] for s in range(rank)) for j in range(n)] for i in range(n)]
        @lru_cache(None)
        def wick(key):
            if not key:return F(1)
            return sum(K[key[0]][key[j]]*wick(key[1:j]+key[j+1:]) for j in range(1,len(key)))
        def symm():
            A=[[F(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i,n):A[i][j]=A[j][i]=F(rng.randrange(-4,5),3)
            return A
        A,B,C=symm(),symm(),symm()
        def moment(*As):
            p=len(As)
            return sum(wick(tuple(sorted(ij)))*prodcoef(ij,As,p) for ij in product(range(n),repeat=2*p))
        def prodcoef(ij,As,p):
            out=1
            for j in range(p):out*=As[j][ij[2*j]][ij[2*j+1]]
            return out
        a,b,c=moment(A),moment(B),moment(C)
        val=moment(A,B,C)-a*moment(B,C)-b*moment(A,C)-c*moment(A,B)+2*a*b*c
        assert val==8*tr(mat(mat(mat(mat(mat(K,A),K),B),K),C))
    return 54

print(f"{n} actual weak Haar divergence jets with zero linear coefficient; {nonzero} nonzero quadratic")
print(f"{gauss_examples()} exact Gaussian Wick cumulants including singular covariance")

from itertools import combinations
import sympy as sp
orient=list(combinations(range(4),2))
ix=0
for N in [2,4]:
    phases=[sp.I**(4*i//N) for i in range(N)]
    for idx in product(range(N), repeat=4):
        u=[phases[j]-1 for j in idx]
        v=sum((x*sp.conjugate(x) for x in u),sp.S(0)).expand()
        if v==0:
            E=sp.zeros(6)
            assert idx==(0,0,0,0)
        else:
            D=sp.Matrix(6,4,lambda a,j: (u[orient[a][0]] if j==orient[a][1] else
                                         -u[orient[a][1]] if j==orient[a][0] else 0))
            E=(D*D.H/v).applyfunc(sp.expand)
            assert E.H==E
            assert (E*E-E).applyfunc(sp.expand)==sp.zeros(6)
            assert sp.trace(E)==3
        ix+=1
print(f"{ix} exact periodic Fourier curl projection blocks, including zero modes")
