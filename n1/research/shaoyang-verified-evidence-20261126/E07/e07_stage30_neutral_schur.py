"""Pointwise neutral-color Schur certificate and charged cubic control."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path
import io
import numpy as np
from scipy.linalg import expm
with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_phase_reduction.py")))
U0,e,f,x,y,hopf,test,step,marks,gen=map(mod.__getitem__,("U0","e","f","x","y","hopf","test","step","marks","gen"))
for root in (x,y):
    count=0
    for i,j in combinations(range(4),2):
        cyc=((i,1),(j,1),(i,-1),(j,-1))
        for k in range(4):
            p=root
            for mu,sg in cyc[k:]+cyc[:k]:
                q=step(p,mu,sg)
                edge=(p if sg==1 else q,mu)
                assert edge not in (e,f)
                count+=int(edge in marks)
                p=q
    assert count==1
M=F(100,47); re=F(3,1000); rf=F(4,1000); h=F(3,1000)
b=2*(re+rf); bs=2*re; bt=2*rf
s=lambda p: 2*M*b*p+2*M*M*b*b
cross=2*M*bs*bt+4*M*M*b*(bs+bt)+8*M**3*b*b
K=h*h*(2*M**3*s(bs)*s(bt)+M*M*cross)
assert K<F(77,10**8)
a,bphase=.006,.007
af,bf=F(6,1000),F(7,1000)
x2=2*(16*M*M+4)*af*bf
center_variation=h*h*M*M*(af*s(bs)+bf*s(bt))
ratioerr=K*af*bf+x2/(1-x2)*center_variation
assert x2<1 and ratioerr<F(4,10**11)
print("weighted F ratio axis-reduction error",float(ratioerr))
def moments(amps):
    out=[]
    r,q=amps
    for tt,ss in [(0,0),(a,0),(0,bphase),(a,bphase)]:
        U=U0.copy()
        if r or q:
            U[e]=hopf(r,tt,1.0);U[f]=hopf(q,ss,0.)
        else:
            U[e]=expm(-2*tt*gen[2]);U[f]=expm(-2*ss*gen[2])
        out.append(test(U))
    def inc(i):
        return np.linalg.norm(out[3][i]+out[0][i]-out[1][i]-out[2][i])
    return inc(2),inc(3)
z=moments((0.,0.))
q=moments((float(re),float(rf)))
assert z[0]<1e-21
assert z[1]>1e-18
assert q[0]<float(K)*a*bphase
print("exact clover fixed-mark read count 1 per endpoint")
print("neutral Schur cross Lipschitz",float(K),"rectangle bound",float(K)*a*bphase)
print("nonzero-transverse F/B mixed tensor norms",*q)
print("zero-transverse F/B mixed tensor norms",*z)
