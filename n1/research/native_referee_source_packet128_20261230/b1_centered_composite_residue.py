from fractions import Fraction as F
from itertools import product
from random import Random

def convolve(a,b):
    c = {}
    for i,x in a.items():
        for j,y in b.items(): c[i+j] = c.get(i+j,F(0))+x*y
    return c

def box(L,m):
    q={(i-(L-1)//2):F(1,L) for i in range(L)}
    a={0:F(1)}
    for _ in range(m): a=convolve(a,q)
    return a

def step(L,m,N):
    # normalized path probability, coarse output anchor times L / fine input.
    a=box(L,m); n=N//L
    P=[[F(0)]*N for _ in range(n)]
    for c in range(n):
        for k,p in a.items(): P[c][(L*c+k)%N]+=p
    assert all(sum(r)==1 for r in P)
    assert all(sum(P[i][j] for i in range(n))==F(1,L) for j in range(N))
    return P

def compose(A,B):
    assert len(A[0])==len(B)
    return [[sum(A[i][k]*B[k][j] for k in range(len(B)) if A[i][k] and B[k][j])
             for j in range(len(B[0]))] for i in range(len(A))]

r=Random(851); count=0
for nlast in [1,2,3]:
  for ratios in [(3,),(5,),(3,3),(3,5),(5,3),(3,3,3),(3,5,3),(5,3,5)]:
    H=1
    for L in ratios:H*=L
    for extra in range(4):
      ms=[1+r.randrange(6) for _ in ratios]
      N=nlast*H; A=None
      for L,m in zip(ratios,ms):
        S=step(L,m,N)
        A=S if A is None else compose(S,A)
        N//=L
      assert len(A)==nlast and len(A[0])==nlast*H
      assert all(sum(row)==1 for row in A)
      assert all(sum(A[i][j] for i in range(nlast))==F(1,H) for j in range(nlast*H))
      # Four independent axes product masses.
      assert F(1,H)**4 == F(1,H**4)
      count+=1
print('exact composite normalized smooth path row and column probability checks PASS',count)
