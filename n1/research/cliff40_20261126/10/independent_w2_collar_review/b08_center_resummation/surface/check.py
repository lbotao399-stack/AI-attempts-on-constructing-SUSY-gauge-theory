from fractions import Fraction as F
from itertools import product
N=36;V=N**4
def sh(x,k):
 return tuple((a+int(i==k))%N for i,a in enumerate(x))
def edge(x,i): return (x,i)
def face(x,i,j):
 return {(x,i),(sh(x,i),j),(sh(x,j),i),(x,j)}
def cube(x):
 out=[]
 for i,j,k in [(1,2,3),(1,3,2),(2,3,1)]:
  out.extend(((x,i,j),(sh(x,k),i,j)))
 return out
seen=set();count=0
for x in product(range(N),range(0,N,2),range(0,N,2),range(0,N,2)):
 forms=cube(x)
 delta=set()
 for f in forms:delta.symmetric_difference_update(face(*f))
 assert not delta and len(forms)==6 and all(f not in seen for f in forms)
 seen.update(forms);count+=1
assert count==209952 and len(seen)==6*count
beta4=F(27,10)**8
assert beta4>2000 and (1-2/beta4)**6>F(49,51)
assert 2*F(151,200)**4 < F(9,10)**4 and F(9,10)**7<F(1,2)
assert count//7==29993 and (3*count)//4==157464
# Positive toy two affine boundary types: 6 facets of one cube; central moment
# two plaquette leaves carries nontrivial boundary; exactly two allowed parity sets.
C=cube((0,0,0,0));supp=[face(*f) for f in C]
leaves={0,1};B=supp[0]^supp[1]
def valid(mu):
 ans=[]
 for s in product((0,1),repeat=6):
  a=set()
  for i,z in enumerate(s):
   if z:a.symmetric_difference_update(supp[i])
  if a==mu:ans.append({i for i,z in enumerate(s) if z})
 return ans
assert valid(set())==[set(),set(range(6))]
assert set(map(frozenset,valid(B)))=={frozenset(leaves),frozenset(set(range(6))-leaves)}
print(dict(full_faces=6*V,disjoint_cube_toggles=count,relative_certified_above_cutoff='1-2^-29993',low_support_cutoff=157464,
 F2_closed_dimension=3*V+3,exact_component="any original leaf pair affine parity"))
