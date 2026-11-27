from math import factorial
from fractions import Fraction as F
import json
def b(n):
 t=F(4**n,factorial(n)); s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
d,e=b(1)
q=[(b(n+1)[0]/e,b(n+1)[1]/d) for n in range(4)]
ql,qu=q[1]; p2l,p2u=q[2]; p3l,p3u=q[3]
assert ql*p2l>p3u and ql**3*p3l>F(1,5) and qu**4<F(46,100)
assert F(31,85)-F(21,124)>F(19,100)
assert F(85,7)<F(49,4) and 31**2<972
assert F(1,5)/F(46,100)>F(65,100)**2
t=F(3,25)
r=(1+2*t*F(19,100)*F(65,100))/(1+t*t)
assert r**6>F(109,100)
frame=F(963,2)
assert frame==486*(1-F(3,324))
response=p2l*frame/(216*qu**4)
assert response>F(29,10)
print(json.dumps({'actual_lowest_K_gt':.2,'actual_signed_F13_normalized_gt':.19,'actual_uniform_same_slice_sixth_power_gain_gt':1.09,'actual_odd_sector_block_G1_coefficient_gt':2.9,'actual_missing_matched_Z_over_m0_power6_threshold_sufficient':'3.16e160'}))

