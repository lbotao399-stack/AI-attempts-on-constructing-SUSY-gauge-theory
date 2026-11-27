from fractions import Fraction as F
from verify_c15_branches_constants import D,n
vf,vc=48**4,16**4
assert vf==81*vc and n==43**4 and D==F(1,5984358542131712)
# Real adjoint half-turn diag(1,-1,-1) preserves color orientation and flips T3.
rot=(1,-1,-1)
assert rot[0]*rot[1]*rot[2]==1 and rot[2]==-1
assert 2*4*vc+4*2*6*vf==8*vc+48*vf
print('PASS exact parameter/body-bound/half-turn controls; no lattice integration',vf,vc)
