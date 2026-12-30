#!/usr/bin/env python3
"""Exact finite diagonal/rotated generator identities with z=e^-1 formal.
Rational substitutions check algebra, not spectral theorem/continuum physics."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod
rng=Random(0x219A)
def tr(A):return [list(x) for x in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in tr(B)] for row in A]
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scl(A,c):return [[c*x for x in a] for a in A]
def eye(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def diag(xs):return [[x if i==j else Q(0) for j in range(len(xs))] for i,x in enumerate(xs)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def rot(n,i,j):
    A=eye(n)
    A[i][i]=A[j][j]=Q(3,5);A[i][j]=Q(-4,5);A[j][i]=Q(4,5)
    return A
def conj(U,X):return mm(mm(U,X),tr(U))
nmat=nv=nd=nc=0
for n in range(1,9):
    for rep in range(14):
        # One vacuum always; optional degeneracy allows commuting spatial
        # rotation. lambda>=0 as required by contraction.
        lamb=[0]+[rng.randrange(0,20) for j in range(n-1)]
        if n>=3:lamb[2]=lamb[1]
        U=eye(n)
        if n>1:
            for _ in range(4):
                i,j=rng.sample(range(n),2);U=mm(U,rot(n,i,j))
        assert mm(U,tr(U))==eye(n)
        H=conj(U,diag(list(map(Q,lamb))))
        for z in [Q(1,10),Q(1,2),Q(9,10)]:
            # Formal algebraic substitution z in (0,1) in exp(-1)
            # formulas B=1-z^(lambda+1), A=B/(lambda+1).
            vals=[1-z**(j+1) for j in lamb]
            A=conj(U,diag([a/(j+1) for a,j in zip(vals,lamb)]))
            B=conj(U,diag(vals))
            E1=conj(U,diag([z**j for j in lamb]))
            assert B==sub(eye(n),scl(E1,z))
            assert mm(add(H,eye(n)),A)==B
            assert mm(H,A)==sub(B,A)
            assert tr(A)==A and tr(B)==B and tr(H)==H
            assert mm(B,A)==mm(A,B)
            assert all(a>0 for a in vals)
            Binv=conj(U,diag([1/a for a in vals]))
            assert mm(B,Binv)==eye(n)
            assert mm(add(H,eye(n)),mm(A,Binv))==eye(n)
            nmat+=1
            x=[Q(rng.randrange(-5,6)) for i in range(n)]
            assert dot(x,mv(H,x))>=0
            assert mv(H,mv(A,x))==mv(sub(B,A),x)
            y=[Q(rng.randrange(-3,4)) for i in range(n)]
            assert dot(mv(H,x),y)==dot(x,mv(H,y))
            vacuum=mv(U,[Q(1)]+[Q(0)]*(n-1))
            assert mv(H,vacuum)==[Q(0)]*n
            assert mv(E1,vacuum)==vacuum
            assert mv(A,vacuum)==[(1-z)*v for v in vacuum]
            nv+=1
            # Exact edge/average derivative difference and inverse-domain
            # relation on finite vectors (in infinite dimension A not onto).
            u=mv(A,x);der=mv(sub(A,B),x)
            assert der==[-a for a in mv(H,u)]
            assert mv(A,mv(Binv,[a-b for a,b in zip(u,der)]))==u
            nd+=1
            # Same generator commutes with exact time matrix and a spatial
            # unitary in degenerate eigenspaces.
            G=conj(U,rot(n,1,2)) if n>=3 else eye(n)
            assert mm(H,E1)==mm(E1,H)
            assert mm(H,G)==mm(G,H)
            assert mm(G,tr(G))==eye(n)
            nc+=1
# Unbounded diagonal exact analytic proxy. For E(t)e_n=e^-nt e_n,
# A_n=(1-e^-(n+1))/(n+1), B_n=1-e^-(n+1), domain ranA
# iff sum (n+1)^2|v_n|² finite. v_n=1/(n+1) lies in l² but
# weighted domain norm partial sums diverge linearly.
for N in [1,2,4,8,16,64,128]:
    v=[Q(1,i+1) for i in range(N)]
    assert sum(t*t for t in v)<=2
    assert sum((i+1)**2*t*t for i,t in enumerate(v))==N
# Negative controls.
mut=[]
def kill(name,cond):assert cond,name;mut.append(name)
z=Q(1,2);lam=Q(3);A=(1-z**(lam+1))/(lam+1);B=1-z**(lam+1)
kill('flip sign of H',(-lam+1)*A!=B)
kill('drop e^-1 in B (vacuum B zero)',1-z**0==0 and 1-z>0)
kill('wrong exp sign (lambda=1 B zero)',1-z**(1-1)==0 and 1-z**2>0)
kill('wrong sign of endpoint derivative',A+B!=-lam*A)
kill('omit product-rule A contribution',-B!=-lam*A)
kill('mistake dense range of A for all l²',sum(Q(1,i+1)**2 for i in range(128))<=2 and sum((i+1)**2*Q(1,i+1)**2 for i in range(128))==128)
kill('arbitrary noncommuting spatial matrix',mm(diag([0,1]),rot(2,0,1))!=mm(rot(2,0,1),diag([0,1])))
print(f'PASS {nmat} exact finite A,B,H and onto identities, {nv} positivity/symmetry/vacuum vector checks, {nd} derivative/inverse-domain checks, {nc} time and space commutation checks.')
print('PASS 7 finite partial-sum checks of the analytic l² proper-domain example.')
print('KILLED '+str(len(mut))+' explicit mutation/scope checks: '+', '.join(mut))
