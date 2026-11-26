"""Exact remote tag-law shift and common normalization invariance."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
data=run_path(str(Path(__file__).with_name("hit_source_null_separator.py")))
F_minus,F_plus=data["F1"],data["F2"]
S_minus,S_plus=-1,1

def cumulants(p,scale=F(1),common_score=F(0)):
    w0,w1=scale*(1-p),scale*p
    m=w0+w1
    f=w0*F_minus+w1*F_plus
    s=w0*(S_minus+common_score)+w1*(S_plus+common_score)
    fs=w0*F_minus*(S_minus+common_score)+w1*F_plus*(S_plus+common_score)
    return (m,f,s,fs),fs/m-f*s/m**2
u=F(1,4)
at0=cumulants(F(1,2))[1]
minus=cumulants(F(1,2)-u)[1]
plus=cumulants(F(1,2)+u)[1]
assert plus==minus and (plus-at0)==F(1,106080)
d=F_plus-F_minus
assert plus-at0==-2*d*u*u
assert -4*d==F(1,3315)  # exact second derivative at the balanced point
assert cumulants(F(1,2)+u,F(37,3))[1]==plus
assert cumulants(F(1,2)+u,F(37,3))[0]!=cumulants(F(1,2)+u)[0]
assert cumulants(F(1,2)+u,F(37,3),F(15,7))[1]==plus
print("frozen projected F,S values; only remote tag probability changes")
print("R(0)",at0,"R(+1/4)=R(-1/4)",plus,"second derivative", -4*d)
print("common body or score-only factor cancels; tag-dependent weighting does not")
