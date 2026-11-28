from pathlib import Path
from fractions import Fraction as F
import json,hashlib
N=36;V=N**4;Vs=N**3;M=3*V+1
dat=Path(__file__).with_name('receipt.txt').read_bytes()
assert hashlib.sha256(dat).hexdigest()=='e0194d0b0174558e1a80b6d89f7f6d86f6f1693bc56f361748a8d8a32c0d55d4'
rec=json.loads(dat.decode().split('whole-cap')[0])['origin_spatial_averaged']
delta=F(1,2**43);eps=48*delta; b=F(11,5);u=F(31,10);v=F(16,5);g=900
assert (F(1,864)-16*delta)*g>1
assert u*(1+g*16*delta)<v
e=4*216*(2*eps*v*b+u*v*b*b*16*delta+eps**2*g)
assert e<F(15,10**8)
for mass in ('-1/2592','-1/1000000','0','1/2592'):
 x={k:F(a[0]) for k,a in rec[mass]['amplitude'].items()}
 p=F(rec[mass]['P_exact'])
 ep=e*sum(abs(x[k]) for k in ('d1','d2','tau1','tau2'))+2*e*e
 if mass.startswith('-'): assert p-ep>0
 else: assert p+ep<0
 print('P interval',mass,float(p-ep),float(p+ep))
# Whole cap D perturb: c1,c2,tau1,tau2 each bounded by 10 (simple Ew and B bounds).
assert F(-13079116,52734375)+40*e+2*e*e < F(-248,1000)
assert N*delta<F(1,100)
# Upper and lower shifted action, Pf and partition loose exact exponents.
assert F(1)+F(8,5*N)+24*delta<F(21,20)
assert F(11,4)**2<8 and (1-F(1,2592))**6>F(1,2)
assert F(9,8*N*N)>F(2,2592)
assert (4+F(1,2592))**2+4<21 and 21<2**5
mu_hi=128*M-8-85*V
mu_lo=134*M+51*V
print(dict(e=float(e),D_strict_upper='-0.248',anchor_orbit=144,lower_exp=mu_lo,upper_exp=mu_hi))
