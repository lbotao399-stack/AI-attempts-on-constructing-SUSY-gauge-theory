"""Original beta8 magnetic separated receiver, compiled to a same-field 2-RHS operator action."""
from hashlib import sha1
from pathlib import Path
for k,v in {"ward_sample":"6ba66af49d6d1b7c92b030c2ca137bc2cb092a71","wilson_gauge":"0ac42690945dd6bbf5146ef2114547ef09c5673b","hermitian":"d0b2963fd68bd8ef1f53fb93ecd7ced9dcb2bfa7"}.items():
    x=Path(__file__).with_name(k+".py").read_bytes()
    assert sha1(f"blob {len(x)}\0".encode()+x).hexdigest()==v
import numpy as np
import ward_sample as w
from wilson_gauge import curvature
def spin(G,x):
    return np.einsum("ij,...jc->...ic",G,x,optimize=False) if x.ndim==3 else np.einsum("ij,...jcr->...icr",G,x,optimize=False)
def native_setup(u,geo,m,row=2):
    if row not in (2,3): raise ValueError("original lower-spin row")
    V=len(geo[0]); n=int(geo[0][:,0].max())+1
    if n!=18 or V!=18**4: raise ValueError("expected original geometry N18")
    if not np.isfinite(m) or abs(m)>1/(12*18**4): raise ValueError("mass cap")
    walk,rot=w.shifts(u,geo)
    fs,_=curvature(u,geo)
    B=np.einsum("xpc,pi->xic",fs[:,3:],w.BIVECTOR[3:,row,:],optimize=False).conj()/np.sqrt(n**3)
    tt=geo[0][:,0]
    def mat(x):return (4+m)*x+w.hop(x,walk,rot)
    return B,tt,mat

def eval_short(B,tt,mat,solve,origin=0,atol=5e-10):
    if origin !=0:raise ValueError("the pinned contract fixes AP source slice 0")
    b0=np.where((tt==0)[:,None,None],B,0)
    rhs=np.stack((b0,spin(w.G5,b0)),axis=-1)
    Y=solve(rhs)
    if Y.shape!=rhs.shape or not np.isfinite(Y).all():raise ValueError("bad solve")
    resid=mat(Y)-rhs
    eps=np.sqrt(np.sum(np.abs(resid)**2,axis=(0,1,2)))
    if max(eps)>atol:raise ArithmeticError("native D residual exceeds contract")
    out={}
    for t in (4,5,6):
        W=B[tt==t]
        forward=np.sum(W.conj()*Y[tt==t,:,:,0])
        reverse=np.sum(spin(w.G5,W).conj()*Y[tt==t,:,:,1]).conj()
        out[t]={'forward':complex(forward),'reverse':complex(reverse),'raw':float((reverse-forward).real/2)}
    return out,list(map(float,eps))
