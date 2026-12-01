"""Exact arithmetic conditional SU(2) two-knob scaffold; no physical input claimed."""
from fractions import Fraction as F
from itertools import product
from replay_november_scaffold import fsolve

def replay(L,N,z,w):
    # x = joint UV displacement in the common coarse-normalized gauge/mass chart.
    # Exact affine toy branch, respecting tail dependence and a relevant L mass map.
    n=2*(N+1)
    A=[[F(0)]*n for _ in range(n)]
    v=[F(0)]*n
    for s in range(N+1):
        v[s]=z+sum(F(1,65536*(j+1)**2) for j in range(s))
        v[N+1+s]=w/F(L**s)-sum(F(1,128*L**(s-j)) for j in range(s))
        for j in range(s):
            dc=F((-1)**j,4096*(j+1)**2)
            A[s][j+1]+=dc
            A[s][N+1+j+1]+=dc/2
            A[N+1+s][j+1]-=F(1,64*L**(s-j))
            A[N+1+s][N+1+j+1]+=F(1,32*L**(s-j))
    q=max(sum(map(abs,row)) for row in A)
    assert q<F(1,32)
    assert max(abs(t)+sum(map(abs,row)) for t,row in zip(v,A))<1
    X=fsolve([[F(i==j)-a for j,a in enumerate(row)] for i,row in enumerate(A)],v)
    B,M=X[:N+1],X[N+1:]
    assert B[0]==z and M[0]==w
    for s in range(N):
        D=F(1,65536*(s+1)**2)+F((-1)**s,4096*(s+1)**2)*(B[s+1]+M[s+1]/2)
        G=F(1,128)+B[s+1]/64-M[s+1]/32
        assert B[s+1]-B[s]==D
        assert M[s]==L*M[s+1]+G
    x=[F(0)]*n
    d=max(map(abs,X))
    for t in range(8):
        assert max(abs(a-b) for a,b in zip(x,X))<=d*q**t
        x=[a+sum(b*c for b,c in zip(row,x)) for a,row in zip(v,A)]
    return N

if __name__=='__main__':
    N=sum(replay(*r) for r in product((3,5,9), (1,4,9), (F(-1,4),F(1,5)), (F(-1,7),F(0),F(1,13))))
    print(N,'exact paired gauge/relevant-mass steps with an independent linear solve')
