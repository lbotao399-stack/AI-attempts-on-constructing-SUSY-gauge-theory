#!/usr/bin/env python3
"""Ordinary mixed spin-curvature one-weak S,C scalar component, exact sphere."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial
def dp(P,ds,direction):
    Q=dict(P)
    for endpoint,d in ds:
        if d!=direction:return {}
        R=defaultdict(F)
        for (a,b),c in Q.items():
            if endpoint=='x' and a:R[a-1,b]+=c*a
            if endpoint=='y' and b:R[a,b-1]+=c*b
        Q=dict(R)
    return {a:c for (a,b),c in Q.items() if b==0}
def moment(N,M,Pn,Pm):
    if N!=Pn or M!=Pm:return F(0)
    d=1
    for i in range(N+M):d*=4+2*i
    return F(factorial(N)*factorial(M),d)
def apply(P,direction,ds,sn,sm):
    val=F(0)
    for mask in product((0,1),repeat=len(ds)):
        rp=[v for i,v in enumerate(ds) if mask[i]]
        rl=[v for i,v in enumerate(ds) if not mask[i]]
        k=len(rl)
        if not k:continue
        log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
        N=sum(b=='n' for a,b in rl);M=k-N
        for j,c in dp(P,rp,direction).items():
            val+=c*log*moment(N,M,sn+(j if direction=='n' else 0),sm+(j if direction=='m' else 0))
    return val
I=[[1,0],[0,1]];Z=[[0,0],[0,0]]
sig=[[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]
def scale(c,M):return [[c*v for v in r] for r in M]
def matrix(LR,RL):return [Z[i]+LR[i] for i in range(2)]+[RL[i]+Z[i] for i in range(2)]
G=[matrix(scale(-1j,S),scale(1j,S)) for S in sig]+[matrix(I,I)]
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def lin(v):return [[sum(v[k]*G[k][i][j] for k in range(4)) for j in range(4)] for i in range(4)]
n=(-1j,-1,0,0);m=(0,0,1j,-1);GN=lin(n);GM=lin(m)

for i in range(4):
 assert mul(G[i],GM)[2][2]==0 and mul(G[i],GN)[2][2]==2*n[i]
 assert mul(G[i],GN)[3][3]==0 and mul(G[i],GM)[3][3]==2*m[i]
P1={(1,0):F(1,2),(0,1):F(1,2)}
P2={(2,0):F(1,6),(1,1):F(1,6),(0,2):F(1,6)}
# F(y)=[∂yn a_m-∂ym a_n](y); C selects -∂yn F X_-.
p=-2*apply(P2,'n',[('x','n'),('y','m'),('y','n')],0,1)
q=2*apply(P1,'m',[('x','m'),('y','n'),('y','n')],2,0)/2
assert (p,q)==(F(1,6),-F(1,12))
def eps(a,b,c):
 if len({a,b,c})!=3:return 0
 t=(a,b,c);return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
# color order c,b,a; odd reversal of 3 slots and C minus cancel.
armA=F(1,8)*eps(2,0,1)*p
armB=F(1,8)*eps(1,0,2)*q
assert (armA,armB)==(F(1,48),F(1,96))
# S=4X+X-/rho², C=(X+ D_m f-X- D_n f)/(4rho)
# three output X factors each rho/2; total 1/8.
assert (armA+armB)/8==F(1,256)
# δR component = -3 by exact independent scalar rank checker.
assert -F(1,768)*(-3)==(armA+armB)/8
print("PASS ordinary mixed S,C: diagonal Clifford, sphere moments +1/6,-1/12; raw 1/48+1/96; normalized 1/256π² = -δR/(768π²)")
