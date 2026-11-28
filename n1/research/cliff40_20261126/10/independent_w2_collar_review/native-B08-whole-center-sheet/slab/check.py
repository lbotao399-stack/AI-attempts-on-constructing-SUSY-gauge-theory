from fractions import Fraction as F
from itertools import product
V=18**3
O=(0,0,0)
N=[tuple(s if j==i else 0 for j in range(3)) for s in (1,-1) for i in range(3)]
plus={(-1,0,1),(0,0,2),(0,1,-1),(0,1,1),(0,2,0),(1,-1,0),(1,0,1),(1,1,0),(2,0,0)}
outer=[{tuple(a+b for a,b in zip(x,y)) for y in N}-{O} for x in N]
assert all(len(v)==5 for v in outer) and len(set.union(*outer))==18
assert tuple(2*len(v&plus)-5 for v in outer)==(3,3,3,-3,-3,-3)
assert all(tuple(a-b for a,b in zip(x,y)) not in N for x in N for y in N)
assert 3-20*F(1,10**7)-1 > F(31,16)
R=(1+F(1,2**31))**6
assert R<1+F(1,2**27)
L=F(15,16)**2*(1-864*100*8*F(1,10**7))
U=1/(1-864*100*8*F(1,10**7))
# E Haar e^(48x) > 2^24/16 by x in [1/2,3/4]; zero mixture weight ≤10/M.
p0_bound=F(160,2**24)
deficiency=F(3,4)+3*p0_bound
ratio=3-U/L*deficiency
sealed=3-(U/L)*R/4
cancel=(U*R-L)/(2*L)
assert ratio>2 and sealed>F(267,100) and cancel<F(157,1000)
print(dict(spatial_sites=V, active_exterior_spins=V-1, bonds=3*V, star_external=[5]*6,
          preferred_mixed_bound=float(cancel), preferred_align_lower=float(sealed),
          whole_slab_ferromagnetic_lower=float(ratio)))
assert ratio > F("2.01520036")
