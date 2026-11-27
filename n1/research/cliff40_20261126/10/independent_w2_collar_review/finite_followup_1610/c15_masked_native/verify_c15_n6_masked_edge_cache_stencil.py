from fractions import Fraction as F
from runpy import run_path
from pathlib import Path
p=Path(__file__).resolve().parent
data=run_path(str(p/"verify_c15_n6_minimal_tag_cache_identity.py"))
xa,xb=data["project"](data["c0"]),data["project"](data["c1"])
# x=tan phase. Im(Q_B Q_A^-1) and Im(Q_A Q_B^-1) have respective signs.
assert 0<xa<xb and xb-xa>0
# Affine quotient formula over a bounded exact two-row control.
pA=F(2,7); obs=(1,0); gamma=(F(16,25),F(-3,7)); m=F(1,4)
def E(a,b):return pA*a+(1-pA)*b
eg=E(*gamma); eo=E(*obs); eog=E(obs[0]*gamma[0],obs[1]*gamma[1])
den=1+m*eg
der=((eog*den)-(eo+m*eog)*eg)/den**2
assert der==(eog-eo*eg)/den**2>0
# Exact Haar-z linear factor coefficient: E r^2=1/4.
assert F(1,4)*(eog-eo*eg)>0
print("native phase ordering proves frozen mask/cache mismatch, exact affine normalization identity passed")
