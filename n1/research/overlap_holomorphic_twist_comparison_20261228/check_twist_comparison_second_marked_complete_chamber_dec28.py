#!/usr/bin/env python3
"""Exact finite dotted chamber, reverse derivative/sphere/Clifford and formal shifts."""
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial
from collections import defaultdict
# Rank4 SU2 weight zero raising matrix to three-plus states, pair indexing.
cols=list(combinations(range(4),2)); A=[[F(i in p) for p in cols] for i in range(4)]
rank=0
for j in range(len(cols)):
    inds=[i for i in range(rank,4) if A[i][j]]
    if not inds:continue
    i=inds[0];A[rank],A[i]=A[i],A[rank]
    div=A[rank][j];A[rank]=[v/div for v in A[rank]]
    for i in range(4):
        if i!=rank and A[i][j]:
            f=A[i][j];A[i]=[x-f*y for x,y in zip(A[i],A[rank])]
    rank+=1
    if rank==4:break
assert rank==4
# Sym ranks a,b,k+1; epsilon pairing counts solved by all cross edges.
allowed=[]
for a,b,k in product(range(4),repeat=3):
    if a>b or a+b+k!=3:continue
    r=(a,b,k+1)
    xy=r[0]+r[1]-r[2];xz=r[0]+r[2]-r[1];yz=r[1]+r[2]-r[0]
    if min(xy,xz,yz)<0 or any(x%2 for x in (xy,xz,yz)):continue
    if a==b:continue # only (1,1,1) has contraction to symmetric spin, color anti kills b exchange
    allowed.append((a,b,k))
assert allowed==[(0,2,1),(1,2,0)]
# Reverse gauge derivative in P2 background soft m, spectator p_n.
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
P2={(2,0):F(1,6),(1,1):F(1,6),(0,2):F(1,6)}
val=apply(P2,'m',[('x','n'),('x','m'),('y','m')],1,0)-apply(P2,'m',[('x','m'),('x','m'),('y','n')],1,0)
assert val==F(1,6)
gg=F(1,2)*(-1)*val
assert gg==-F(1,12)
# Dotted +,+ gamma component.
I=[[1,0],[0,1]];Z=[[0,0],[0,0]]
sig=[[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]
def scale(c,M):return [[c*v for v in r] for r in M]
def matrix(LR,RL):return [Z[i]+LR[i] for i in range(2)]+[RL[i]+Z[i] for i in range(2)]
G=[matrix(scale(-1j,S),scale(1j,S)) for S in sig]+[matrix(I,I)]
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def lin(v):return [[sum(v[k]*G[k][i][j] for k in range(4)) for j in range(4)] for i in range(4)]
n=(-1j,-1,0,0);m=(0,0,1j,-1);GN=lin(n);GM=lin(m)
for i in range(4):
    assert mul(G[i],GM)[2][2]==0
    assert mul(G[i],GN)[2][2]==2*n[i]
P1={(1,0):F(1,2),(0,1):F(1,2)}
val2=-2*apply(P1,'n',[('y','m'),('x','n')],0,1)
assert val2==F(1,3)
mixed=-F(1,4)*val2
assert mixed==-F(1,12)
assert gg/128==mixed/128==-F(1,1536)
# Exact formal r1 moment for reverse source. b-hit: C1−,kernel−,color+,pref−.
formal_b=(-F(1,16))*F(1,16)*(-1)*(-1)*1*F(1,6)
# c-hit: C1−,kernel+,color−,pref− after θ crossing.
formal_c=(-F(1,16))*F(1,16)*(-1)*1*(-1)*F(1,6)
assert formal_b==formal_c==-F(1,1536)
assert (gg+mixed)/128==formal_b+formal_c==-F(1,768)
print("PASS rank4 dotted invariant dimension2 + chamber distributions, reverse gauge1/6 mixed1/3, gamma +2N, -1/1536-1/1536=-1/768; formal r1 independently agrees")
