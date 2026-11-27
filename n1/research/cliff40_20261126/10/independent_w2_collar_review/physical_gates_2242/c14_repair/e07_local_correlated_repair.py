from collections import Counter
from itertools import product
from fractions import Fraction as F
from math import comb

def fusion(X,Y):
 Z=Counter()
 for a,x in X.items():
  for b,y in Y.items():
   for k in range(abs(a-b),a+b+1,2): Z[k]+=x*y
 return Z
one_spin_channel=Counter({0:2,2:2}) # Lambda^*(adjoint) = 2*scalar + 2*adjoint.
fock=fusion(one_spin_channel,one_spin_channel)
assert fock=={0:8,2:12,4:4}
assert sum((n+1)*m for n,m in fock.items())==64
# Endpoint Gauss multiplicities for screened edge (n=2), dressed 3+1, and vacuum.
assert fusion({2:1},fock)[0]==12
assert fusion(fusion({3:1},{1:1}),fock)[0]==16
assert fusion({1:1},{1:1})[0]==1
assert fusion(fusion({3:1},{1:1}),{0:1})[0]==0 # no gauge-only abbreviated plaquette
# General selection rule n <= 4 + sum(other star edge labels).
for B in range(8):
 for j in range(B+5,B+9):assert fusion({j:1},fusion({B:1},fock))[0]==0
# Feasible proof ledger inherits interval arithmetic in e07_physical_cutoff.py.
print('native site Fock multiplicities j=0/1/2:', dict(fock))
print('screened edge j=1 multiplicity at each end =12; shortened flagged plaquette endpoints multiplicity =16.')
d=F(".00017699614035133379")
c2=F(".00017232970598202526")
trace_lb=12**2*c2+4*16**2*d
assert trace_lb>F(".20604")
print("bare physical trace correction >.20604 from verified orthogonal sectors; no norm rescaling applied.")
