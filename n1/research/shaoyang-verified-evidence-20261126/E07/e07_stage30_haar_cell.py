"""Exact one-link SU(2) Haar cap/cell preflight; no Haar quadrature."""
import mpmath as mp
import numpy as np
from scipy.linalg import expm
from contextlib import redirect_stdout
from runpy import run_path
from pathlib import Path
import io
mp.mp.dps=65
with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_pointwise.py")))
run=mod["run"]
sites,step,gen=mod["sites"],mod["step"],mod["gen"]
x,y=(0,0,0,0),(1,1,1,1)
marks={(step(x,2,1),1),(step(y,2,1),1)}
theta=mp.mpf("0.012")
U0={(z,k):(expm(float(theta)*gen[2]) if (z,k) in marks else np.eye(2)) for z in sites for k in range(4)}
run.__globals__["m"]=-1/2592
A,B,pf,_=run(U0)
dcenter=max(np.linalg.norm(u-np.eye(2),2) for u in U0.values())
assert .0059<dcenter<.0061
idx=np.unravel_index(np.abs(A[2]).argmax(),A[2].shape)
a,b=[mp.mpf(abs(T[2][idx])) for T in [A,B]]
assert a>0 and b>0
M=mp.mpf(100)/47
rb=mp.mpf('.01')
f_L,b_L=mp.mpf("2.09"),mp.mpf(2264)
def cap(d):
    alpha=2*mp.asin(d/2)
    return (alpha-mp.sin(alpha)*mp.cos(alpha))/mp.pi
ratio=lambda r,s:cap(r)/cap(s)
print("restricted per-link exact cap mass",mp.nstr(cap(rb),18))
print("log10 restricted product over 324 links",mp.nstr(324*mp.log10(cap(rb)),18))
print("one-link comparator and cubic selected magnitudes",mp.nstr(a,16),mp.nstr(b,16))
for name,signal,slope in [('F',a,f_L),('B',b,b_L)]:
    d=signal/(10*slope)
    w=(8*M+24)*d
    err=mp.exp(w)-1
    result=ratio(rb,d)
    print(name,"10% cap radius",mp.nstr(d,10),"relative weight error",mp.nstr(err,10),
          "one-link restricted coverage lower bound",mp.nstr(result,10))
    assert d<mp.mpf("1e-7") and result>1e15
# Exact algebraic cap-volume scale bounds, valid for any 0<d<=.02.
for d in [rb,mp.mpf("1e-8"),mp.mpf("1e-13")]:
    assert (2/mp.pi)*(d**3/3-d**5/15) <= cap(d)
    assert cap(d) <= (2/(3*mp.pi))*((mp.mpf("1.001")*d)**3)
