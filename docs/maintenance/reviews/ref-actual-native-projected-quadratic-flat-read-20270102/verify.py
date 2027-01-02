from fractions import Fraction as F
# Exact infinitesimal color-singlet cancellation for 3x3 arbitrary coefficients
# of an adjoint linear derivative, under proper pi rotations. A global invariant
# linear functional must be equal to each rotation of its input.
rots=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
assert all(sum(r[i] for r in rots)==0 for i in range(3))
from itertools import product
n=0
for v in product(range(-2,3),repeat=3):
 for a in product(range(-2,3),repeat=3):
  assert sum(sum(ai*vi*si for ai,vi,si in zip(a,v,r)) for r in rots)==0
  n+=1
print("PASS exact adjoint first-variation average cases",n)
