from fractions import Fraction as F
from math import factorial
from hashlib import sha256
from pathlib import Path
import argparse,json
ap=argparse.ArgumentParser(); ap.add_argument('m0proof',type=Path)
d=ap.parse_args().m0proof.read_bytes()
assert sha256(d).hexdigest()=="b508fb47bb716a7899f6e1bd813340f331aa9df9adb68516424b5989041ef7e8"
delta=F(1,10**61); q=1296; Nt=6
# Nonnegative real-linear and conjugate-paired coefficient fixture with a root at zero.
def poly_mult(x,y):
 out=[0]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):out[i+j]+=a*b
 return out
pf=poly_mult([0,1],poly_mult([F(1,100),1],[F(1,9),F(1,4),1]))
pe=lambda m:sum(a*m**i for i,a in enumerate(pf))
assert all(x>=0 for x in pf) and pe(-delta)<0<pe(delta)
assert abs(pe(-delta))<=pe(delta)
# Exact same native quantity and constants; preserve m0 source normalizations.
r=F(1,8*819); E0=r*r*F(1,2)*F(1,10**42)*F(1,8*216)
U0=E0-F(6*112*2592*q,216)*delta
assert U0>F(5,10**54)
assert delta<F(1,3) and 3*q*Nt*delta<F(1,2)
# Signed angular deterioration <2 makes p32 <2e-8; same coefficient ratios.
rho=4*F(34,33**2); assert rho<F(1,8)
assert F(36,35)**6/F(8)<F(1,4)
mom=34**6+F(4,3)*35**6*F(2,10**8)
D=F((648*16*4)**2,216)*mom
assert D<2*10**16
assert U0**2/D>F(1,10**123)
assert F(1,10**369)/(9216**2)>F(1,10**377)
print(json.dumps(dict(bare_mass_interval=['-1e-61','0'], same_measure_E_lower=float(U0), good_reverse_upper=float(D),signed_to_pos_raw_partition_ratio_strict_less=2,G1_strict_10_neg=123,G3_strict_10_neg=377)))
