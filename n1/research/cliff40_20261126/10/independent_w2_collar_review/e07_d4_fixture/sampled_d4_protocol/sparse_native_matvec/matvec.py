"""Original AP Wilson operator on full site-spin-color blocks. No solver."""
import numpy as np

def original_su2_adjoint(u):
    # Keep the original exactly in its own quaternion convention, including 2w²−1.
    w=u[...,0]; v=u[...,1:]
    eye=np.eye(3)
    R=(2*w*w-1)[...,None,None]*eye+2*v[...,None]*v[...,None,:]
    for i in range(3):
        j=(i+1)%3; k=(i+2)%3
        R[...,j,k]-=2*w*v[...,i]
        R[...,k,j]+=2*w*v[...,i]
    return R

class WilsonMatvec:
    def __init__(self,u,N,projectors,gamma5,*,ap_time=True,tile=64):
        u=np.asarray(u)
        if N<4 or N%2 or u.shape!=(N**4,4,4) or u.dtype!=np.float64 or not np.all(np.isfinite(u)):
            raise ValueError('need finite f64 original even N4+ quaternion field')
        if not isinstance(tile,int) or tile<1:raise ValueError('bad tile')
        P=np.asarray(projectors)
        if P.shape!=(8,4,4):raise ValueError('bad projector shape')
        self.R=original_su2_adjoint(u)
        self.N=N; self.V=N**4; self.tile=tile; self.ap_time=ap_time
        self.G5=gamma5
        self.P=P
        self.slots=[np.nonzero(x) for x in P]
        self.active=[np.unique(k[1]) for k in self.slots]

    def __call__(self,q,x):
        x=np.asarray(x)
        if x.ndim!=4 or x.shape[:3]!=(self.V,4,3) or x.dtype!=np.complex128 or not np.isfinite(q):
            raise ValueError('need c128 [site,spin,color,RHS], finite q')
        y=q*x
        n=self.N
        for begin in range(0,self.V,self.tile):
            ids=np.arange(begin,min(begin+self.tile,self.V),dtype=np.int64)
            z=y[begin:begin+len(ids)] # basic-slice view, not an advanced index copy
            for mu in range(4):
                stride=n**(3-mu); coord=(ids//stride)%n
                for b,sgn in enumerate((1,-1)):
                    d=2*mu+b
                    wrap=(coord==(n-1 if sgn==1 else 0))
                    dst=ids+sgn*stride*(1-n*wrap)
                    R=self.R[ids,mu] if sgn==1 else self.R[dst,mu].transpose(0,2,1)
                    cols=self.active[d]
                    v=np.einsum('xij,xsjk->xsik',R,x[dst[:,None],cols[None,:]])
                    if self.ap_time and mu==0:v[wrap]*=-1
                    for i,j in zip(*self.slots[d]):
                        z[:,i]-=self.P[d,i,j]*v[:,np.searchsorted(cols,j)]
        return y

    def adjoint(self,q,x):
        if not np.isreal(q):raise ValueError('adjoint formula needs real mass')
        s=lambda v:np.einsum('ab,xbik->xaik',self.G5,v)
        return s(self(q,s(x)))

