"""Exact finite positive-orbit support comparison; no lattice prevalence claim."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys
P=Path(sys.argv[1])
for f,h in [('center_quotient_covariant_transport.md','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),('clip_entropy134.md','910b34a068585baa255d1135b4571d86ac7204f4'),('collective134.md','97ad7d945335f44be0571344c4142ff9559f9e96')]:
 b=(P/f).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# Positive, not necessarily normalized raw densities over three latent labels on each side.
# Good labels lose neither support nor more than factor C in the paired state.
C=2;n=0;cross=0
for a in product((0,1,2,5),repeat=3):
 for b in product((0,1,2,5),repeat=3):
  D,E=sum(a),sum(b)
  if D+E==0:continue
  bad=lambda x,y:sum(i for i,j in zip(x,y) if i>C*j)
  m,k=bad(a,b),bad(b,a)
  assert C*E>=D-m and C*D>=E-k
  # Unused Q for zero-density configurations set to one.
  q,p=(F(m,D) if D else 1),(F(k,E) if E else 1)
  if q<=F(1,2) and p<=F(1,2):assert D and E and F(1,2*C)<=F(E,D)<=2*C
  # Orbitwise probability of forward or backward failure bounded by true mean of Q.
  if max(q,p)>F(1,2):
   assert D+E<=2*(1+2*C)*(m+k)
   if min(q,p)<=F(1,2) and D and E:cross+=1
  n+=1
assert cross>0
assert 3-4*F(109845,64000)<-3
print(n,'true weighted two-state orbits;',cross,'one-sided posterior exceptions; union and physical power: OK')
