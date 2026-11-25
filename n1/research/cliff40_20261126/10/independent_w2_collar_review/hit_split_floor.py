"""Verify rooted absolute floor if every bare outlet is split at a common core root."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import numpy as np

d=run_path(str(Path(__file__).with_name("hit_raw_endpoint.py")))
P, vr, vi, D, err=(d[k] for k in ("P","vr","vi","D","err"))
floor=F(0); nonzero=0; faces=[]
for (mu,s),proj in P.items():
    pr=np.rint(2*proj.real).astype(np.int64)
    pi=np.rint(2*proj.imag).astype(np.int64)
    face=0 if s<0 else 8
    ls=[]
    for u in product(range(9),repeat=3):
        z=u[:mu]+(face,)+u[mu:]
        br=pr@vr[z]-pi@vi[z]; bi=pi@vr[z]+pr@vi[z]
        l=max(F(0), F(max(int(abs(br).max()),int(abs(bi).max())),2*D)-err)
        ls.append(l)
    assert len(ls)==729
    nonzero+=sum(x>0 for x in ls)
    faces.append(sum(ls,F(0)))
    floor+=faces[-1]
assert floor > F(1699,10000)
# W5 with full support P plus at least one outlet: gamma comparison at one shared root.
max_floor=F(1,69000)
assert floor > 11724*max_floor
print("outlets with positive bound:",nonzero)
print("sum across faces:",[float(f) for f in faces])
print("rooted exact subtotal:",str(floor),float(floor))
print("uniform attenuation, if common, must be < ",float(max_floor/floor),"fraction of the unit-weight raw amplitudes")
