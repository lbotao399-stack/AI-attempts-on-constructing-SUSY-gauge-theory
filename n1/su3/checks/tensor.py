"""Mixed-shell improvements and the two tensor transformations on the full conserved first jet."""
from low import G, C, t, E, D, axes, close, eye
import numpy as np
from itertools import permutations

eps=np.zeros((4,)*4)
for p in permutations(axes):
    eps[p]=(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
dot=np.einsum
spin=(G[:,None]@G[None,:]-G[None,:]@G[:,None])/4
for i in axes:
    u=1j*G[0]@G[1]@G[2]@G[3]@G[i]
    close(u.T@C@u,C)
for sign in (1,-1):
    v=t if sign==1 else t.swapaxes(1,2)
    e=E if sign==1 else D
    u=v.conj()/2
    close(dot('mab,nab->mn',u,v),eye(4))
    sl=slice(0,2) if sign==1 else slice(2,4)
    S=spin[:,:,sl,sl]
    def correct(r,orientation=1):
        # sign times Q R, plus the mirrored improvement for the dual.
        c1=r.swapaxes(0,1)-dot('mn,ii...->mn...',eye(4),r)
        c3=dot('mnij,ij...->mn...',eps,r)
        return c1/2+orientation*sign*c3/4
    trial=eye(16).reshape(4,4,16)
    def defect(orientation):
        y=correct(trial,orientation)
        y-=dot('mn,iiz->mnz',eye(4),y)/4
        a=dot('mbc,nad,mnz->bcadz',v,v,y)
        return a-a.swapaxes(0,2)
    close(defect(1),0)
    assert np.max(abs(defect(-1)))>=1

    # Arbitrary d_l J_{m,a} with the two trace entries eliminated.
    z=eye(32).reshape(4,4,2,32)[...,:30]
    z[3,3]=-dot('iiaz->az',z)
    close(dot('iiaz->az',z),0)
    j=dot('mbc,lmaz->lbcaz',v,z)
    h=dot('ab,lbcaz->lcz',e,j)/2
    qr=dot('mbc,lbcgz->lmgz',u,j-4/3*dot('ab,lcz->lbcaz',e,h))
    other=2/3*dot('mbc,ab,lgc,ldz->gmadz',u,e,v,h)
    other+=2/3*dot('mbc,gb,lac,ldz->gmadz',u,e,v,h)
    qt=dot('nad,gmadz->mngz',u,dot('lgd,lmaz->gmadz',v,z)-other)
    result=qt-correct(qr)
    first=dot('mlga,lnaz->mngz',S,z)
    close(result,-(first+first.swapaxes(0,1))/2)
print("Both dual signs, all 16 improvement entries and all 30 conserved derivatives per chirality passed")
