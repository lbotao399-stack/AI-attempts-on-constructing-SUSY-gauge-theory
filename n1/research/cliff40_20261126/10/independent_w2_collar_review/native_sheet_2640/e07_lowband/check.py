import hashlib,sys,json
from fractions import Fraction as F
from math import factorial
import numpy as np
from pathlib import Path
p=Path(sys.argv[1]); assert hashlib.sha256(p.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(p.parent)); from ward_sample import GAMMA,PROJECTORS
C=GAMMA[0]@GAMMA[2]
assert np.array_equal(C.T,-C)
for j,g in enumerate(GAMMA):
 assert np.array_equal(g.T@C,-C@g)
 A=C@PROJECTORS[2*j]
 assert np.array_equal(-((C@PROJECTORS[2*j+1]).T),A)
 assert np.linalg.matrix_rank(A)==2 # separately exact from projector identity and trace
 assert np.array_equal(PROJECTORS[2*j]@PROJECTORS[2*j],PROJECTORS[2*j])
 assert np.trace(PROJECTORS[2*j])==2
def bess(n):
 t=F(4**n,factorial(n)); s=t
 for k in range(1,80):
  t=t*16/(k*(k+n));s+=t
 tnext=t*16/(80*(80+n))
 return s,s+tnext/(1-F(16,81*(81+n)))
def q(n):
 lo,hi=bess(n+1); dlo,dhi=bess(1);return lo/dhi,hi/dlo
a,b=q(4),q(5)
assert a[0]>F(2139,10000) and b[0]>F(109,1000)
assert a[0]**644*b[0]**4 > F(1,10**436)
assert all(q(i)[0]>q(i+1)[1] for i in range(5))
# ratio of even-label per-factor heat prices; 4 is worst.
assert q(4)[1]<q(2)[0]**2
assert q(5)[1]/q(4)[0] < min(q(1)[0],q(3)[0]/q(2)[1])
# 1294 available Grassmann bilinears, even degree consumption of top rates.
assert (1296-2)//2==647
assert a[0]**643*b[0]**4 > F(1,10**435) # sharpen by occupation count
# e^u relative tail is bounded here by absolute tail for 0<=u<=16.
t=F(16**81,factorial(81))/(1-F(16,82))
assert 648*t<F(1,10**20)
print(json.dumps({'native_spin_rank_and_backward_fold':'verified','q4':[float(x) for x in a],'q5':[float(x) for x in b],'beta8_D_over_Haar_L2_cap':'1e435','projector_coefficients_per_link':91,'sites':216,'spatial_links':648,'spatial_plaquettes':648,'max_relative_Wilson_tail_80_all_plaquettes':float(648*t),'scope':'real symbol/claimed spectral caps; integral moments not evaluated'}))

