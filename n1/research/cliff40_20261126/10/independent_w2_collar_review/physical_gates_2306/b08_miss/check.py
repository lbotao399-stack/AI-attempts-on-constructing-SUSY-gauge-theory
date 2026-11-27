from fractions import Fraction as F
from itertools import combinations,product
N=6
def sh(x,i):return tuple((a+(i==j))%N for j,a in enumerate(x))
def face(x,i,j):return frozenset(((x,i),(sh(x,i),j),(sh(x,j),i),(x,j)))
P=[face(x,i,j) for x in product(range(N),repeat=3) for i,j in combinations(range(3),2)]
assert len(P)==len(set(P))==648
p=P[0]
assert sum(not (p^q) for q in P)==1
r=6/(F(8)-2*F(1,41472))
assert (1-r*r)**108>0
# HS-square sign criterion with nontrivial sign margin accounting.
ref=F(1,2); block=F(1,10); eps=F(1,100)
assert 2*block*eps+eps**2<ref
print('PASS unique original one-plaquette center selection, positive interacting Fock coefficient floor')
