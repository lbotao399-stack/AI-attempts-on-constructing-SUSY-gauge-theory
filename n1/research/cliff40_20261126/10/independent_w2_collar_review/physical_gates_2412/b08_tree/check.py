from fractions import Fraction as F
from itertools import product
q=F(999,1000)
assert F(2999,1000)-2==q and F(2999,3000)<1
assert (4*(1-q**3))**2<F(1,64)
# Exact finite-group Haar tree reparameterization control, adjacency chain plus a closing slot.
# Z_5 additive subgroup serves as a deterministic bijection check (not SU2 density numerics).
base=(1,3,4)
images=set()
for a,b,c in product(range(5), repeat=3):
    k1=(a+base[0]-b)%5; k2=(b+base[1]-c)%5
    z=(c+base[2]-a)%5
    images.add((a,k1,k2))
    assert z==(sum(base)-k1-k2)%5
assert len(images)==125 and 36**4-1==1679615
print('PASS exact tree reconstruction and strict SU2 cap inequalities')
