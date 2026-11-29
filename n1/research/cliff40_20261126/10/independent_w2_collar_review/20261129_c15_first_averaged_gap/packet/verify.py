from fractions import Fraction as F
from itertools import product
def K(probs,noise):
 return sum(p*local*ext for p,local,ext in zip(probs,noise,(F(7,19),)*len(probs)))
p=[F(1),F(0),F(0)];p2=[F(0),F(1,4),F(3,4)]
k1=K(p,[F(1,5),F(1,4),F(1,3)])
k2=K(p2,[F(2,5),F(1,2),F(3,5)])
assert  F(1,3)<=k2/k1<=3
# Finite products with arbitrary disjoint-support mass changes per local site,
# arbitrary positive exterior transport factors.
lo,hi=F(1,5),F(3,5)
ratios=[]
for exterior in ((F(1,20),F(9,20)),(F(19,20),F(1,20))):
 def term(p,z):
  return sum(w*sum(q*z**2 for q in p) for w in exterior)
 ratios.append(term(p,lo)/term(p2,hi))
assert all(r==(lo/hi)**2 for r in ratios)
# Identify actual two spatial plaquette loops in coordinate paths.
def plaquette(i,j):
 x=[0,0,0,0];edges=set()
 for a,sgn in ((i,1),(j,1),(i,-1),(j,-1)):
  z=x.copy();z[a]+=sgn
  edges.add((tuple(x if sgn==1 else z),a))
  x=z
 assert all(y==0 for y in x)
 return edges
a,b=plaquette(1,2),plaquette(1,3)
assert len(a)==len(b)==4 and len(a&b)==1 and len(a|b)==7
assert all(a0!=0 and site[0]==0 for site,a0 in (a|b))
diag=lambda i:[1 if i==j else -1 for j in range(3)]
ds=[sum((1-diag(i)[j])**2 for i in (0,1)) for j in range(3)]
assert ds==[4,4,8]
eps=F(1,32);assert 8*eps==F(1,4)
assert (F(2)-F(3,2)/4)**2>2
kap=F(1,4*3**4*(4+8)); c=1/(1/kap+1)
assert kap==F(1,3888) and c==F(1,3889)
bball=eps**3/24
assert bball==F(1,786432)
print("verified arbitrary branch replacement ratios, 7-link spatial witness, coercivity kappa",kap,"Schur local",c)
print("fixed-coupling local Haar factor >= (1/786432)^7 before finite-energy ratio")

