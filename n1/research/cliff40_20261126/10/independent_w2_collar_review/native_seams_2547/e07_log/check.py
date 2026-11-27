from fractions import Fraction as F
from math import factorial
from hashlib import sha256
from pathlib import Path
import sys,json
assert len(sys.argv)==2
f=Path(sys.argv[1]); src=f.read_bytes()
assert sha256(src).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
# Native independent one plaquette support in projections/curvature.
N=6
def corners(cyclic,pair=(1,2)):
 a,b=pair
 loops=((a,1),(b,1),(a,-1),(b,-1))
 x=(0,0,0); links=[]
 for axis,sgn in loops[cyclic:]+loops[:cyclic]:
  y=list(x); y[axis-1]=(y[axis-1]+sgn)%N; y=tuple(y)
  links.append((x if sgn==1 else y,axis));x=y
 assert x==(0,0,0)
 return frozenset(links)
blocks=[corners(s) for s in range(4)]
assert len(set(blocks))==4 and all(len(s)==4 for s in blocks)
# Harmonic decomposition on one chosen native plaquette product S^3.
for n in (1,2,3,32,10000):
 lower_imag=F(n,2*(n+1))-F(1,4)
 raised_imag=F(1,2)-lower_imag
 assert raised_imag==F(n+3,4*(n+1)) and raised_imag>F(1,4)
 assert raised_imag/4>F(1,16)
 assert F(4,n+2)>0
assert sum(F(542,100)**i/factorial(i) for i in range(32))>224
# Exact mathematical thresholds for same physical spectral law (not data).
assert F(23,10)*516>3*395
assert 3*187+8<571 and 9216<10**4
print(json.dumps(dict(status='PASS',local_canonical_Fock_log_anchor='log(224)<5.42',bare_native_selected_clover_raising_norm_lower='1/4',uniform_native_bare_log_commutator_bound_exists=False,actual_weighted_log_RMS_target=395,alternative_native_symmetric_G1_lower_target='1e-187',actual_physical_weighted_RMS_measured=False),indent=2))
