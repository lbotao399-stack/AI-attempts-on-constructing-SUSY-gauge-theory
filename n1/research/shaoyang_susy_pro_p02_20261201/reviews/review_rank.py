#!/usr/bin/env python3
"""Independent exact review fixture; finite algebra, not a physical endpoint."""
from fractions import Fraction as F
import json
def mm(a,b):
 return [[sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)) for j in range(len(b[0]))] for i in range(len(a))]
def tr(a):return [list(x) for x in zip(*a)]
def add(a,b):return [[x+y for x,y in zip(ra,rb)] for ra,rb in zip(a,b)]
def scl(c,a):return [[c*x for x in ra] for ra in a]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def kron(a,b):
 return [[a[i//len(b)][j//len(b[0])]*b[i%len(b)][j%len(b[0])] for j in range(len(a[0])*len(b[0]))] for i in range(len(a)*len(b))]
def rank(a):
 a=[row[:] for row in a];r=0
 for c in range(len(a[0])):
  k=next((i for i in range(r,len(a)) if a[i][c]),None)
  if k is None:continue
  a[r],a[k]=a[k],a[r];s=a[r][c];a[r]=[v/s for v in a[r]]
  for i in range(len(a)):
   if i!=r and a[i][c]:
    s=a[i][c];a[i]=[x-s*y for x,y in zip(a[i],a[r])]
  r+=1
 return r
def cross(v):
 x,y,z=v;return [[F(0),-z,y],[z,F(0),-x],[-y,x,F(0)]]
def rotation(w,v):
 vv=[[x*y for y in v] for x in v]
 return add(add(scl(w*w-sum(x*x for x in v),eye(3)),scl(F(2),vv)),scl(F(2)*w,cross(v)))
gammas=[
[[F(1),F(0),F(0),F(0)],[F(0),F(1),F(0),F(0)],[F(0),F(0),F(-1),F(0)],[F(0),F(0),F(0),F(-1)]],
[[F(0),F(0),F(1),F(0)],[F(0),F(0),F(0),F(1)],[F(1),F(0),F(0),F(0)],[F(0),F(1),F(0),F(0)]],
]
rots=[rotation(F(1,3),[F(2,3),F(2,3),F(0)]),rotation(F(1,2),[F(1,2)]*3)]
gens=[cross([F(i==a) for i in range(3)]) for a in range(3)]
checks=0
for gamma in gammas:
 assert mm(gamma,gamma)==eye(4)
 minus=scl(F(1,2),add(eye(4),scl(-1,gamma)))
 plus=scl(F(1,2),add(eye(4),gamma))
 for R in rots:
  assert mm(tr(R),R)==eye(3)
  for J in gens:
   for seam in [F(1),F(-1)]:
    B=scl(-seam,kron(minus,mm(J,R)))
    C=scl(seam,kron(plus,mm(tr(R),J)))
    E=[[F(0)]*12+B[i] for i in range(12)]+[C[i]+[F(0)]*12 for i in range(12)]
    Q=mm(tr(E),E)
    assert mm(Q,Q)==Q
    assert rank(E)==8
    assert sum(Q[i][i] for i in range(24))==8
    checks+=1
print(json.dumps({"exact_fixtures":checks,"link_derivative_rank":8,"squared_singular_values":"0 or 1","seam_signs":[-1,1],"full_spinor_dimension":4,"full_color_dimension":3,"scope":"finite exact link rank/norm algebra only"},sort_keys=True))
