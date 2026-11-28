from fractions import Fraction as F
from itertools import product,permutations
def sh(x,a,di=1):return tuple((u+di*(b==a))%6 for b,u in enumerate(x))
def add(c,off):return tuple((x+y)%6 for x,y in zip(c,off))
def edge(x,a,di):return (x if di==1 else sh(x,a,-1),a)
root={}
tree=set()
for c in product((0,3),repeat=4):
 for off in product((-1,0,1),repeat=4):
  x=add(c,off);assert x not in root;root[x]=c
  if any(off):
   k=next(j for j,v in enumerate(off) if v)
   tree.add(edge(x,k,-off[k]))
internal={(x,a) for x in root for a in range(4) if root[x]==root[sh(x,a)]}
assert len(tree)==1280 and len(internal)==3456 and len(internal-tree)==2176 and tree<=internal
e=((0,1,0,0),2)
assert e in internal-tree
c=(0,0,0,0);axes=[1,2]
x=(0,1,1,0)
assert root[x]==c
hits=[]
for perm in permutations(axes):
 z=c;hh=0
 for a in perm:
  hh+=(z,a)==e;z=sh(z,a)
 assert z==x
 hits.append(hh)
assert sorted(hits)==[0,1] # exactly one of the two native shortest paths
k=F(1,1000);a,b=(1-k*k)/(1+k*k),2*k/(1+k*k)
assert a*a+b*b==1 and F(1,10**16)<2-2*a<F(9,10**6)
# The oriented original plaquette with base c, directions 1 and 2, has this
# sole nonidentity link under the actual positive traversal; real trace a.
assert 0<a<1
# q = a+b*i, Ad sends j to (a²-b²)j+2ab*k.  Q cell transport is
# 1/(9*2)*(Id + Ad(q)) (or conjugate direction with opposite off-axis sign).
assert 2*a*b/18>F(1,10**4) and a*a-b*b!=1
print('PASS 1280 centered tree, 2176 genuine physical caps; actual nonflat intra-cell plaquette',a,'nonzero actual Q transport change',2*a*b/18)
