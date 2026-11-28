N=6
from itertools import product
site=lambda x,j,k:tuple((v+(k if a==j else 0))%N for a,v in enumerate(x))
edges={}
for c in product(range(0,N,3),repeat=4):
 for j in range(4):
  path=[(site(c,j,k),j) for k in (0,1,2)]
  for a in path:
   assert a not in edges
   edges[a]=(c,j)
  y=site(c,j,1)
  assert sum(v%3!=0 for v in y)==1
  assert edges[(site(y,j,-1),j)]==edges[(y,j)]
for y,j in tuple(edges):
 if sum(v%3!=0 for v in y)==1:
  assert all((y,k) not in edges and (site(y,k,-1),k) not in edges for k in range(4) if k!=j)
print('PASS exact literal ratio-three private midpoint/path incidence including the two-cell periodic torus')
