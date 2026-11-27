"""Rational finite epsilon controls for explicit repeated N2/N6 field, no matrix work."""
from fractions import Fraction as F
import json
e=F(1,2**40)
g0=F(1,50)
assert e+e*e<g0/2
R=8000*e;Rp=10_000*e*e
a0,a1=F(654,10000)-R,F(656,10000)+R
h0,h1=F(1,1500)-R,F(1,1400)+R
b1=F(1,4000)+R
assert 0<h0<h1
small=F(1,2592)
points=list(map(F,("0","0.064","0.0652","0.0658","0.067")))
bounds={}
for t in points:
 lo,hi=a0-t,a1-t
 alo=F(0) if lo<=0<=hi else min(abs(lo),abs(hi))
 ahi=max(abs(lo),abs(hi))
 bounds[t]=(alo*alo-h1*h1,ahi*ahi-h0*h0+b1*b1)
assert bounds[points[1]][0]>0 and bounds[points[2]][1]<0 and bounds[points[3]][1]<0 and bounds[points[4]][0]>0
# For t in each bracket, sign of derivative differs from -2(alpha-t) by ≤6 Rp.
assert a0-points[2]>3*Rp and points[3]-a1>3*Rp
assert max(abs(a0),abs(a1),h1,b1)+max(points)<1
assert e*e*max(points)<small
# Scalar site gauge moves AP sign of a N6 edge to each period-two seam.
eta=[1,1,-1,-1,1,1]
assert [eta[i]*eta[(i+1)%6]*(-1 if i==5 else 1) for i in range(6)]==[1,-1]*3
assert (6//2)**4 == 81
out=dict(epsilon=str(e),margin_scaled_F=str(R),selected_rational_roots_bracket=[
 [str(-e*e*points[2]),str(-e*e*points[1])],
 [str(-e*e*points[4]),str(-e*e*points[3])]],
 g_signs=[int(lo>0)-int(hi<0) for lo,hi in bounds.values()],
 negative_pf_test_masses=[str(-e*e*points[2]),str(-e*e*points[3])],
 rank_defect_each=2,pf_root_order_each=1,
 scope="Exact bound arithmetic derived from chosen physical tangent K certificate; no matrix factor")
print(json.dumps(out,indent=2))

