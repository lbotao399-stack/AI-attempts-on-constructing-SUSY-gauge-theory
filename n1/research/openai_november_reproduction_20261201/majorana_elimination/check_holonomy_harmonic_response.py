"""Directed interval for the isolated harmonic first correction in the original mass ratio."""
from fractions import Fraction
from pathlib import Path
import runpy

source = runpy.run_path(str(Path(__file__).with_name("check_finite_thermal_negative_ward.py")))
iv = source["iv"]
iv.dps = 42
period, mass = 36, Fraction(-1,2592)
p, q = source["thermal_ward"](period, mass, compact_holonomy=True, return_amplitudes=True)
a = 1+iv.mpf(mass.numerator)/mass.denominator
v = [3*a**(t-1)/(period*(1+a**period)) for t in (12,24)]
dv = [(-1)**i*(a-1/a)*v[i]/2 for i in range(2)]
h = [[(v[i]-v[1-i])/9, (dv[i]-dv[1-i])/9, dv[i]/9] for i in range(2)]
den = -(p[0]*q[2]+q[0]*p[2])
ratio = (p[1]*q[2]-q[1]*p[2])/den
dnum = h[0][1]*q[2]+p[1]*h[1][2]-h[1][1]*p[2]-q[1]*h[0][2]
dden = -(h[0][0]*q[2]+p[0]*h[1][2]+h[1][0]*p[2]+q[0]*h[0][2])
bounds = source['rational_enclosure']((dnum-ratio*dden)/den,10**14)
assert bounds == (24644043,24644044), bounds
print("10^14 times the universal harmonic response is enclosed by", bounds)
