#!/usr/bin/env python3
"""Exact derivative/sphere/Clifford/color arithmetic for the two ordinary first-weak arms.
No interacting lattice or functional integration."""
from itertools import product
from fractions import Fraction as F
from math import factorial
from collections import defaultdict

# Derivative directions n,m; endpoint x,y. P_j monomial X^a Y^b with X=p(x), Y=p(y).
def dp(P, derivatives, p_direction):
    Q=dict(P)
    for place,direction in derivatives:
        if direction != p_direction:return {}
        R=defaultdict(F)
        for (a,b),v in Q.items():
            if place=='x' and a:R[a-1,b]+=v*a
            if place=='y' and b:R[a,b-1]+=v*b
        Q=dict(R)
    return {a:v for (a,b),v in Q.items() if b==0}

def moment(N,M,Pn,Pm):
    if N!=Pn or M!=Pm:return F(0)
    k=N+M
    denom=1
    for i in range(k):denom*=4+2*i
    return F(factorial(N)*factorial(M),denom)

def apply(P, direction, derivative_list, spectator_n, spectator_m, spectator_factor):
    val=F(0)
    for mask in product((0,1),repeat=3):
        rp=[d for i,d in enumerate(derivative_list) if mask[i]]
        rl=[d for i,d in enumerate(derivative_list) if not mask[i]]
        k=len(rl)
        if not k:continue
        lc=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
        N=sum(d=='n' for a,d in rl);M=k-N
        for a,pc in dp(P,rp,direction).items():
            val+=pc*lc*spectator_factor*moment(N,M,spectator_n+(a if direction=='n' else 0),spectator_m+(a if direction=='m' else 0))
    return val

D1=[('x','n'),('y','m'),('y','m')]
D2=[('x','m'),('y','n'),('y','m')]
P1={(1,0):F(1,2),(0,1):F(1,2)}
P2={(2,0):F(1,6),(1,1):F(1,6),(0,2):F(1,6)}
A=apply(P1,'n',D1,0,2,F(1,2))-apply(P1,'n',D2,0,2,F(1,2))
B=apply(P2,'m',D1,1,0,F(1))-apply(P2,'m',D2,1,0,F(1))
assert (A,B)==(-F(1,6),F(1,3))
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    t=(a,b,c)
    return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
gg=F(1,2)*(eps(2,1,3)*A+eps(1,2,3)*B)
assert gg==F(1,4) # raw g/pi²

# Native gamma blocks, exact Gaussian integer arithmetic.
I=[[1,0],[0,1]];Z=[[0,0],[0,0]]
sig=[[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]
def scalar(c,M):return [[c*v for v in r] for r in M]
def matrix(LR,RL):
    return [Z[i]+LR[i] for i in range(2)]+[RL[i]+Z[i] for i in range(2)]
G=[matrix(scalar(-1j,S),scalar(1j,S)) for S in sig]+[matrix(I,I)]
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def lin(v):return [[sum(v[k]*G[k][i][j] for k in range(4)) for j in range(4)] for i in range(4)]
n=(-1j,-1,0,0);m=(0,0,1j,-1)
GN=lin(n);GM=lin(m)
assert mul(GN,GM)[3][2]-mul(GM,GN)[3][2]==0
for i in range(4):
    assert mul(G[i],GM)[3][2]==0
    assert mul(G[i],GN)[3][2]==2*m[i]
# mixed kernel raw -g/(4π²)*4 M² times ε321, two root slots and p_m²/2
mixed=-F(1,4)*4*eps(3,2,1)*2*F(1,2)*moment(0,2,0,2)
assert mixed==F(1,12)
# raw input/output conversion: two input factors 64 and 64ρXπ²; output 32ρX.
assert gg/F(128)==F(1,512)
assert mixed/F(128)==F(1,1536)
assert (gg+mixed)/128==F(1,384)
print("PASS gauge moments -1/6, +1/3; mixed Clifford +2M; raw 1/4 + 1/12; normalized 1/512 + 1/1536 = 1/384")
