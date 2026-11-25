from fractions import Fraction as Q
from pathlib import Path
import numpy as np
p=np.load(str(Path(__file__).resolve().parent / "weighted_W2_identity_certificate.npz"))
A=p["A"]; S=int(p["scale"]); W=[int(k) for k in p["weights"]]
V=[int(round(v*10**8)) for v in np.linalg.solve(np.eye(81)-A.T.astype(float)/(S*.72),np.ones(81))]
assert min(V)>0
def ratio(A,w):
    return max(Q(sum(int(x)*y for x,y in zip(row,w)),S*z) for row,z in zip(A,w))
qr=ratio(A,W); ql=ratio(A.T,V)
assert max(qr,ql)<Q(72,100)
fac=1/((1-qr)*(1-ql))
print("right",qr,float(qr),"left",ql,float(ql),"dual hit amplification",fac,float(fac))
np.savez(str(Path(__file__).resolve().parent / "weighted_W2_dual_certificate.npz"),A=A,scale=S,weights_right=W,weights_left=V)
g,m=Q(1,10**8),Q(2,10**9)
gap=Q(19,100)
d=17*g; gm=gap-d; dm=17*(1+g)**8*m
eps=g/gap+(1+g)*d/(gap*gm)
eps+=3*((1+g)*m/gm+(1+g)*(1+m)*dm/(gm*(gm-dm)))
hits=[27*sum(x!=1 for x in np.unravel_index(k,(3,)*4)) for k in range(81)]
pr=max(Q(sum(int(x)*w for x,w in zip(row,W)),S*wi)+eps*h*sum(W)/wi for row,wi,h in zip(A,W,hits))
pl=max(Q(sum(int(x)*v for x,v in zip(row,V)),S*vi)+eps*sum(h*v for h,v in zip(hits,V))/vi for row,vi in zip(A.T,V))
assert max(pr,pl)<1
print("marked q_right/q_left",float(pr),float(pl),"one-hit amplification ≤",float(1/((1-pr)*(1-pl))))
