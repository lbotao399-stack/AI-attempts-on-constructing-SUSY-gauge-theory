from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json,sys
assert len(sys.argv)==2
src=Path(sys.argv[1]);assert sha256(src.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
# Use actual native magnetic Clifford matrices, not an independently imagined row.
s=src.read_text(); prefix=s[s.index('def spin():'):s.index('def shifts(')]
import numpy as np
PLANES=tuple((a,b) for a in range(4) for b in range(a+1,4))
exec(prefix)
for j in (2,3):
 r=BIVECTOR[3:,j,2:]
 w=np.einsum('pa,pb->ab',r.conj(),r,optimize=False)
 assert np.array_equal(w,np.diag([1,2]) if j==2 else np.diag([2,1]))
j={0:0,1:1,2:1,3:0};pairs=[(a,b) for a,b in product(range(4),repeat=2) if j[a]==j[b]]
assert len(pairs)==8 and sum((a+b)%2 for a,b in pairs)==4
assert min(a+2*b for a,b in pairs if a+b)>2
assert sum(a+2*b for a,b in pairs)==36
V=216;N=6;sites=list(product(range(N),repeat=3))
def step(x,a):
 y=list(x);y[a]=(y[a]+1)%N;return tuple(y)
def faces(x,a,b):return frozenset(((x,a),(step(x,a),b),(step(x,b),a),(x,b)))
P=[faces(x,a,b) for x in sites for a,b in ((0,1),(0,2),(1,2))]
assert len(P)==648 and len(set(P))==648
T=Counter(len(x&y) for x in P for y in P)
assert T=={0:411480,1:7776,4:648}
disjoint=[faces(x,0,1) for x in sites if (x[0]+x[1])%2==0]
assert len(disjoint)==108 and len(set.union(*(set(x) for x in disjoint)))==432
band=sum(m*(10**i)*(4**(8-2*i)) for i,m in T.items())
qmin=F(81,100)
assert qmin**4*F(3,4)>F(32,100)
assert qmin**4*F(3,16)*F(1,10**183)/216>F(1,10**187)
assert F(2592,13824)==F(3,16)
print(json.dumps(dict(status='PASS',local_gauss_singlets=8,local_even_and_odd=[4,4],physical_dimension_J0='2^648',physical_parity_dimensions_J0=['2^647','2^647'],minimum_complex128_vector_bytes_J0='2^652',minimum_dense_complex128_operator_bytes_J0='2^1300',minimum_physical_dimension_J1='2^756',pair_plaquette_overlap_counts=T,finite_angular_band_crude_full_link_dimension_upper=band,unweighted_true_P0_J_trace_mean='243*q1^4',minimum_true_P0_nonvacuum_source_norm_squared='3*q1^4/4',sufficient_same_exterior_H_mass_ratio_A='1e-183',sufficient_relative_leakage_B_over_A='1/13824',actual_thermal_A_B_measured=False),indent=2))
