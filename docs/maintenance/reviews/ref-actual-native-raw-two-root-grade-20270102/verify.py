"""Finite exhaustive algebra/geometry diagnostics, not native or continuum proof."""
from itertools import combinations, product
from fractions import Fraction as F
from math import ceil
N=11
dist=lambda x,y:min((x-y)%N,(y-x)%N)
halo=lambda X,r:{z for z in range(N) if any(dist(z,x)<=r for x in X)}
def connected(X):
    if not X:return False
    V={min(X)}
    while True:
        W=V|{z for z in X if any(dist(z,x)<=1 for x in V)}
        if W==V:return W==X
        V=W
cover_checks=0
for k in range(1,N+1):
  for D in combinations(range(N),k):
    for B in range(3):
      A=halo(D,B)
      if connected(A):
        for x,y in product(A,repeat=2):
          assert ceil((dist(x,y)+1)/(2*B+1))<=k
          cover_checks+=1
# Exact mixed coefficient for toy original disjoint tile registry, all flag and zero-mint choices.
# This exercises the compatibility split and single counting, not the native clamp.
mixed_checks=0
tiles=[{0,1,2},{3,4,5},{6,7,8}]
for active in product([False,True],repeat=3):
  for mints in product([F(0),F(2,3),F(-1,2)],repeat=3):
    for x,y in product(range(9),repeat=2):
      Ys=[{x,(x+1)%9},{y,(y+1)%9}]
      J=[{i for i in range(3) if active[i] and T&tiles[i]} for T in Ys]
      X=[T|set().union(*(tiles[i] for i in j)) for T,j in zip(Ys,J)]
      def mult(ids):
        out=F(1)
        for i in ids:out*=mints[i]
        return out
      whole={i for i in range(3) if active[i]}
      b,c,contact=F(2,7),F(-3,5),F(1,11)
      if J[0] and J[1] and X[0]&X[1]:
        # single union key
        both=b*c*mult(J[0]|J[1])*mult(whole-(J[0]|J[1]))
      else:
        assert not J[0]&J[1]
        both=b*c*mult(J[0])*mult(J[1])*mult(whole-(J[0]|J[1]))
      # contact key arbitrary exact single mark set, no independent draw
      H={i for i in whole if tiles[i] & (Ys[0]|Ys[1])}
      mixed=both+contact*mult(H)*mult(whole-H)
      assert mixed==(b*c+contact)*mult(whole)
      mixed_checks+=1
print(f"PASS connected-cover checks={cover_checks}; mixed source checks={mixed_checks}")
