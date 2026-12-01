#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product

def mul(a,b):
    return [[sum(x*y for x,y in zip(ar,bc)) for bc in zip(*b)] for ar in a]
def scale(a,c):
    return [[c*x for x in row] for row in a]
def add(a,b):
    return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def power(a,n):
    out=[[Q(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        out=mul(out,a)
    return out
def trace_word(*args):
    a=args[0]
    for b in args[1:]:
        a=mul(a,b)
    return sum(a[i][i] for i in range(len(a)))
def tens(a,b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]
tests=0
I=[[1,0],[0,1]]
E=[[0,1],[1,0]]
J=[[0,1],[-1,0]]
H=tens(add(I,E),I)
G=tens(I,[[1,0],[0,-1]])
for rho, eps in product((Q(1,2),Q(2,3),Q(3,4)), (Q(-2),Q(-1,5),Q(0),Q(1,6),Q(2))):
    r=rho*rho
    X=tens([[1,0],[0,r]],I)
    root=tens([[1,0],[0,rho]],I)
    A=tens([[eps,1],[1,0]],E)
    D0=mul(mul(root,H),root)
    S=mul(mul(root,A),root)
    ds=scale(mul(mul(root,add(mul(H,A),mul(A,H))),root),Q(1,2))
    k=(1+r)/(1-r)
    B=tens(scale(J,k/2),I)
    D=add(mul(B,A),scale(mul(A,B),-1))
    assert D==tens([[k,-k*eps/2],[-k*eps/2,-k]],E)
    assert mul(G,A)==scale(mul(A,G),-1) and mul(G,D)==scale(mul(D,G),-1)
    tests+=2
    for a,b in product(range(6),repeat=2):
        N=a+b+2
        Z=trace_word(power(X,N))
        dZ=N*trace_word(power(X,N-1),D0)
        num=trace_word(power(X,a),S,power(X,b),S)
        der=sum(trace_word(power(X,j),D0,power(X,a-1-j),S,power(X,b),S) for j in range(a))
        der+=sum(trace_word(power(X,a),S,power(X,j),D0,power(X,b-1-j),S) for j in range(b))
        der+=trace_word(power(X,a),ds,power(X,b),S)+trace_word(power(X,a),S,power(X,b),ds)
        result=(der-num*dZ/Z)/Z
        assert num/Z==(eps**2+r**(a+1)+r**(b+1))/(1+r**N)
        assert result==k*eps*(2-r**(a+1)-r**(b+1))/(1+r**N)
        Dslot=mul(mul(root,D),root)
        assert result==(trace_word(power(X,a),Dslot,power(X,b),S)+trace_word(power(X,a),S,power(X,b),Dslot))/Z
        if a==b:
            M=mul(mul(power(root,a),S),power(root,a))
            assert num==sum(x*x for row in M for x in row)
            tests+=1
        tests+=3
print(f"PASS: {tests} exact graded joined-ward checks")

# Finite character-line representatives: differentiated literal words versus
# the diagonal joined formula, including its boundary telescoping.
def eye(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]
for eig,eps in product(((Q(1),Q(1,4),Q(1,16)),
                        (Q(1),Q(4,9),Q(1,9),Q(1,36))),
                       (Q(-1,3), Q(0), Q(1,7))):
    from math import isqrt
    n=len(eig)
    rn=tuple(Q(isqrt(z.numerator),isqrt(z.denominator)) for z in eig)
    X=[[eig[i]*(i==j) for j in range(n)] for i in range(n)]
    root=[[rn[i]*(i==j) for j in range(n)] for i in range(n)]
    W=[[Q(abs(i-j)==1) for j in range(n)] for i in range(n)]
    H=add(scale(eye(n),2),W)
    A=add(scale(eye(n),eps),W)
    S=mul(mul(root,A),root)
    dX=mul(mul(root,H),root)
    ds=scale(mul(mul(root,add(mul(H,A),mul(A,H))),root),Q(1,2))
    rr=[v/u for u,v in zip(eig,eig[1:])]
    kappas=[(1+r)/(1-r) for r in rr]
    for a,b in product(range(4),repeat=2):
        N=a+b+2
        Z=trace_word(power(X,N))
        dZ=N*trace_word(power(X,N-1),dX)
        num=trace_word(power(X,a),S,power(X,b),S)
        der=sum(trace_word(power(X,j),dX,power(X,a-1-j),S,power(X,b),S) for j in range(a))
        der+=sum(trace_word(power(X,a),S,power(X,j),dX,power(X,b-1-j),S) for j in range(b))
        der+=trace_word(power(X,a),ds,power(X,b),S)+trace_word(power(X,a),S,power(X,b),ds)
        want=2*eps*sum(k*(u**N-v**N) for k,u,v in zip(kappas,eig,eig[1:]))/Z
        assert (der-num*dZ/Z)/Z==want
        assert (want>0)-(want<0)==(eps>0)-(eps<0)
        tests+=2
print(f"PASS: {tests} total exact checks including finite character-line fixtures")
