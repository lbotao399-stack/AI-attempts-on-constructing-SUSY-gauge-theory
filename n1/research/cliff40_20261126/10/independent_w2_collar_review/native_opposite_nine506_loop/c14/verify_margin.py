from fractions import Fraction as F
from itertools import product
# Input bounds rounded outward relative to independently replayed native terminal gates.
# Values use each exterior's original same-law positive reference; absolute prior pad
# can be read back in the sibling proofs rather than identified with an unnormalized D.
cases=(
 ('t1','3.293702994429e-14','1.73e-14','8.21e-17','1.75070e-15','3.45857e-15','2.37913e-17','.0023259083303810717','.0000035218155267',1),
 ('t2','-8.447881348654e-14','1.73e-14','8.21e-17','1.60135e-14','8.43010e-16','1.67760e-14','.0023259116334591688','.0000035095941741',-1),
)
for name,n,rounding,source,common,q2,tail,d,dd,sign in cases:
 n,rounding,source,common,q2,tail,d,dd=map(F,(n,rounding,source,common,q2,tail,d,dd))
 assert d>dd>0
 # Sensitivity check, not a replacement for the actual error derivation.
 r=rounding+source+common+2*q2+2*tail+F('1e-24')
 u=sorted(nx/dx for nx,dx in product((n-r,n+r),(d-dd,d+dd)))
 assert sign*u[0]>0 and sign*u[-1]>0
 print(name,'strict sign even doubling second/higher tail',float(u[0]),float(u[-1]))
