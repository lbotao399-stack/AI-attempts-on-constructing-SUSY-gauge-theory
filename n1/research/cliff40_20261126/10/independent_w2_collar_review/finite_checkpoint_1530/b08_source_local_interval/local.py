"""Exact source-probe dependent bound under the already certified W cutoff."""
from fractions import Fraction as F
from math import isqrt,ceil
import json
x=F(1,32768)
eta=F(1,41472)
def ceil_sqrt(z):
 k=isqrt(z.numerator//z.denominator)
 return k if k*k*z.denominator==z.numerator else k+1
def cap(p,k,abs_mass):
 # spin traces 1 and gamma0 both unitary; time difference weights l1=1.
 if p not in range(3) or k not in range(3) or not 0<=abs_mass<=eta: raise ValueError("out of scope")
 planes_src=(3,3,6)[p]
 planes_sink=(6,3,6)[k]
 # |f_plane|<=2; matrices norm_F^2=4. N^3=216 points on time-slice.
 C2=216*(16*planes_src)*(16*planes_sink)
 return ceil_sqrt(F(C2)/(x-abs_mass)**2)
if __name__=="__main__":
 from fractions import Fraction
 for m in ("0","-1/82944","-1/41472"):
  print(json.dumps(dict(mass=m,uniform_cutoff=str(x),clip_3probes_by_3rows=[[cap(j,k,abs(F(m))) for k in range(3)] for j in range(3)]),sort_keys=True))
