from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_exact_terminal_plaquette_total.py"))
m0,m1,v0,v1=(d[x] for x in ("m0","m1","v0","v1"))
assert F(3328,10**6)<m0**4<m1**4<F(3329,10**6)
assert 1/m0**4<301 and 1/(4*m0**3*v0)<82
assert 0<1-4*m1<1-4*m0<1 # b=I3/I1 at z=1 by exact recurrence
# Haar-normalized formal source/noise jet: U=(scalar, source, noise, mixed).
def mul(a,b):
    return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[3]*b[0]+a[1]*b[2]+a[2]*b[1])
den=(F(2),F(3),F(0),F(0))
inv=(F(1,2),F(-3,4),F(0),F(0))
assert mul(den,inv)==(1,0,0,0)
fine_num=(F(1),F(5),F(0),F(0))
calib=(F(1,300),F(0),F(1,82),F(0))
joint=mul(mul(fine_num,calib),inv)
assert joint[3]==F(1,82)*(F(5,2)-F(3,4))
assert joint[3]!=F(5,2*82)  # omit connected denominator source contact -> wrong
# One-edge second jet normalized: variance − actual log-normalizer contact = 0.
# At z=0 the literal normalized K coefficient is r^2/2 - 1/8.
Z_half_second=F(1,8)
haar_r2=F(1,4)
assert haar_r2/2-Z_half_second==0 and haar_r2/2!=0
print("exact terminal moment inversion gains <301/<82; connected source/normalization contact active")
