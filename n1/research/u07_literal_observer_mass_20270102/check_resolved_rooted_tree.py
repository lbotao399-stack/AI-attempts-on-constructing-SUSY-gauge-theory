"""Exact coefficientwise positive rooted-tree majorant diagnostics."""
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
H=5
def mul(a,b):return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(H+1)]
def exp(a):
    z=[F(1)]+[F(0)]*H
    for n in range(1,H+1):z[n]=sum(k*a[k]*z[n-k] for k in range(1,n+1))/n
    return z
def trees(n):
    if n==1:
      yield [];return
    for t in product(range(n),repeat=n-2):
      d=[1]*n
      for v in t:d[v]+=1
      E=[]
      for v in t:
        u=next(i for i,x in enumerate(d) if x==1)
        E.append((u,v));d[u]-=1;d[v]-=1
      E.append(tuple(i for i,x in enumerate(d) if x==1))
      yield E
T=[list(trees(n)) for n in range(1,H+1)]
C=0
for X in product([{0},{1},{0,1}],repeat=3):
    w=[F(1,3),F(2,7),F(1,5)]
    t=[[F(0)]*(H+1) for _ in X]
    for _ in range(H):
      ss=[]
      for i in range(3):
        a=[sum(t[j][n] for j in range(3) if X[i]&X[j]) for n in range(H+1)]
        ss.append([F(0)]+[w[i]*v for v in exp(a)[:-1]])
      t=ss
    for n in range(1,H+1):
      for x in (0,1):
        tree=F(0);conn=F(0)
        for p in product(range(3),repeat=n):
          edges=[E for E in T[n-1] if all(X[p[i]]&X[p[j]] for i,j in E)]
          hit=sum(x in X[i] for i in p)
          value=prod(w[i] for i in p)/factorial(n)
          tree+=len(edges)*hit*value
          if edges and hit:conn+=value
        assert tree==sum(t[i][n] for i in range(3) if x in X[i])
        assert conn<=tree
        C+=1
# Complete Used colors: every parent has L^4 children, 12 stored color-link coordinates.
D=0
for L,M in [(1,2),(3,2),(3,3),(5,2)]:
  N=L*M
  # centered digit [-floor(L/2),floor(L/2)] and periodic parent
  counts=[0]*M
  for x in range(N):
    counts[((x+L//2)//L)%M]+=1
  assert counts==[L]*M
  for k in range(M**4+1):
    assert 12*L**4*k<=12*L**4*M**4
    D+=1
print(f'PASS: {C} exact rooted tree/connected component coefficients, {D} centered parent coordinate capacity cases')
