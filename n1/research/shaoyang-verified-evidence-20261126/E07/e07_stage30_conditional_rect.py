"""Finite Hopf rectangle cross-error control; no numerical Haar integration."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from fractions import Fraction as F
import io
import numpy as np
with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_phase_reduction.py")))
U0,e,f,hopf,test=map(mod.__getitem__,("U0","e","f","hopf","test"))
M=F(100,47); H=F(48,100)
KF=8*H**2*M**3
KB=H*(16*156*M**4+8*F(18887,100)*M**3)
KW=16*M*M+4
assert KF<18 and KB<31538 and KW<77
r,s=0.003,0.004
a,b=.006,.007
# Both cap centers I, φ=0. Largest rectangle valid endpoint chosen.
def half_width(r):
    return np.arccos((1-.01**2/2)/np.sqrt(1-r*r))
assert a<half_width(r) and b<half_width(s)
def xy(t,u):
    U=U0.copy()
    U[e]=hopf(r,t,1.0); U[f]=hopf(s,u,0.)
    SW, lp, CA,CB=test(U)
    return lp-SW,CA,CB
p00,p10,p01,p11=xy(0,0),xy(a,0),xy(0,b),xy(a,b)
obs=[np.linalg.norm(v+z-x-y) for v,z,x,y in zip(p11,p00,p10,p01)]
cap=[float(K)*a*b for K in (KW,KF,KB)]
assert all(i<=j for i,j in zip(obs,cap))
print("admitted Hopf phase half widths",half_width(r),half_width(s))
print("rational slope ceilings as floats",float(KW),float(KF),float(KB))
print("full-weight/F/B mixed increments observed",*obs)
print("uniform mixed rectangle ceilings",*cap)
print("broader normalized weight-ratio error ceiling",np.expm1(2*cap[0]))
