from fractions import Fraction as Q
from itertools import product,combinations
from math import factorial
def e(x,N=160):
 t=Q(1);s=t
 for j in range(1,N+1):t*=Q(x,j);s+=t
 return s,s+t*Q(x,N+1)/(1-Q(x,N+2))
def tanh(x):
 a,b=e(2*x);return (a-1)/(a+1),(b-1)/(b+1)
t=tanh(8);v=tanh(4)
assert Q('.9999997749296') < t[0] <= t[1] < Q('.9999997749298')
assert t[0]**6>Q('.99999864957')
assert (1+t[0]**6)**27>134215000
print('centered-link identity: tanh8, cube term, 27 disjoint cube constant/empty lower:',float(t[0]),float(t[0]**6),float((1+t[0]**6)**27))
# Each oriented cube face is a signed sum of its four integer link angles in units pi/3.
def sh(x,a,k=1):
 z=list(x);z[a]+=k;return tuple(z)
faces={}
for d,s in product(range(3),(0,1)):
 a,b=[j for j in range(3) if j!=d]; x=sh((0,0,0),d,s)
 sg=(-1)**d*(2*s-1)
 faces[(d,s)]={(x,a):sg,(sh(x,a),b):sg,(sh(x,b),a):-sg,(x,b):-sg}
nodes=list(faces)
need=[3,-1,-1,-1,0,0]
target=dict(zip(nodes,need)); edges={}
for i,u in enumerate(nodes):
 for j,w in enumerate(nodes):
  if j<=i:continue
  es=set(faces[u]).intersection(faces[w])
  if es:
   assert len(es)==1; a=next(iter(es))
   assert faces[u][a]==-faces[w][a]; edges[u,w]=a
# Choose a rooted dual spanning tree, solve from leaves.
par={nodes[0]:None}; order=nodes[:1]
for u in order:
 for w in nodes:
  k=tuple(sorted((u,w)))
  if k in edges and w not in par:par[w]=u;order.append(w)
assert len(order)==6
angles={a:0 for a in set().union(*[set(f) for f in faces.values()])}
want=target.copy()
for u in reversed(order[1:]):
 w=par[u]; edge=edges[tuple(sorted((u,w)))]
 angles[edge]=want[u]*faces[u][edge]
 want[w]+=want[u]
assert want[order[0]]==0
assert [sum(s*angles[b] for b,s in faces[z].items()) for z in nodes]==need
neg=t[0]**3*v[0]**3
assert neg>Q('.997')
print('actual embedded SU2 cube Abelian flux angles pi/3:',need,'nonzero edges:',[(k,v) for k,v in angles.items() if v])
print('closed-cube mod-2 contour signed coefficient <',-float(neg))
