#!/usr/bin/env python3
"""Exact finite independent normal-compression and local derivative controls.
Does not establish the interacting Wilson singular gap or marginal mixing."""
from fractions import Fraction as F
from random import Random
from math import prod
rng=Random(145105)
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return list(map(list,zip(*A)))
def add(A,B):return [[a+b for a,b in zip(row,s)] for row,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(row,s)] for row,s in zip(A,B)]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def comp(A,J):return [[A[i][j] for j in J] for i in J]
def det(A):
    A=[row[:] for row in A];n=len(A);d=F(1)
    for i in range(n):
        p=next((j for j in range(i,n) if A[j][i]),None)
        if p is None:return F(0)
        if p!=i:A[i],A[p]=A[p],A[i];d=-d
        q=A[i][i];d*=q
        for j in range(i+1,n):
            f=A[j][i]/q
            for k in range(i,n):A[j][k]-=f*A[i][k]
    return d
def trace(A):return sum(row[j] for j,row in enumerate(A))
def inv(A):
    n=len(A);U=[row+b for row,b in zip(A,I(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if U[j][i])
        U[i],U[p]=U[p],U[i]
        q=U[i][i];U[i]=[v/q for v in U[i]]
        for j in range(n):
            if j!=i:
                f=U[j][i];U[j]=[a-f*b for a,b in zip(U[j],U[i])]
    return [row[n:] for row in U]
# A strict countercontrol: compress D then square may create a false null space.
D=[[F(0),F(1)],[F(1),F(0)]]
assert comp(mm(tr(D),D),[0])==[[F(1)]] and mm(tr(comp(D,[0])),comp(D,[0]))==[[F(0)]]
lp=0; dp=0; positive=0; grad=0
for n in (9,13,19,23):
    for _ in range(4):
        D=[[F(2) if i==j else F(rng.randrange(-3,4),10) if abs(i-j)==1 else F(0)
            for j in range(n)] for i in range(n)]
        Q=mm(tr(D),D)
        for b in (1,2):
            J=list(range(b,n-b));QJ=comp(Q,J)
            # Rectangular DP_J is the correct local map.
            DJ=[[row[j] for j in J] for row in D]
            assert mm(tr(DJ),DJ)==QJ
            assert det(QJ)>0
            for h in range(1,len(J)+1):assert det(comp(QJ,list(range(h))))>0;positive+=1
            # Interior powers do not see a compression boundary after <=k hops of Q.
            P=I(n);PJ=I(len(J))
            for k in range(1,5):
                P=mm(P,Q);PJ=mm(PJ,QJ)
                for i in range(2*k,len(J)-2*k):
                    for j in range(2*k,len(J)-2*k):
                        assert P[J[i]][J[j]]==PJ[i][j]
                        lp+=1
            # Local D variation: derivative Q=D^T E+E^T D, compressed without lost rim.
            x=J[len(J)//2]
            E=[[F(i==x and j==x) for j in range(n)] for i in range(n)]
            dQ=add(mm(tr(D),E),mm(tr(E),D))
            EJ=[[row[j] for j in J] for row in E]
            dQJ=add(mm(tr(DJ),EJ),mm(tr(EJ),DJ))
            assert dQJ==comp(dQ,J)
            # Gram log-det/4 equals real log det D/2 derivative in full space.
            assert trace(mm(inv(Q),dQ))/4==trace(mm(inv(D),E))/2
            grad+=1
            th=F(3,7)
            Dt=add(D,[[th*v for v in row] for row in E])
            Qt=mm(tr(Dt),Dt)
            rhs=add(add(Q,[[th*v for v in row] for row in dQ]),[[th*th*v for v in row] for row in mm(tr(E),E)])
            assert Qt==rhs;dp+=1
print(f"PASS {lp} interior exact polynomial path blocks, {positive} principal Gram positivity checks, {dp} exact Q expansions, {grad} full/local derivative identities, one false square-compression control")
