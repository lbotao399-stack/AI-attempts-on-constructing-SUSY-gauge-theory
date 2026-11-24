"""All 32^3 spatial momenta, literal four-spin matrices, and both split-link endpoints."""

from itertools import combinations, product

import numpy as np


def compute():
    n, t = 32, 15
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1., -1.])
    gamma = [np.kron(sx, v) for v in (sx, sy, sz)] + [np.kron(sy, np.eye(2))]
    eye = np.eye(4)
    planes = list(combinations(range(4), 2))
    magnetic = list(combinations(range(1, 4), 2))
    tensor = np.zeros((3,2,5,6,3), dtype=complex)
    for i,(a,b) in enumerate(planes):
        blade = gamma[a]@gamma[b]
        vertices = [-blade@gamma[0], gamma[b] if a==0 else 0*eye, blade]
        for j,(r,s) in enumerate(magnetic):
            bar = -gamma[r]@gamma[s]
            for op,x in enumerate(vertices):
                for row,R in enumerate([eye,gamma[0]]):
                    for k,v in enumerate([eye]+gamma):
                        tensor[op,row,k,i,j] = np.trace(R@x@v@bar)/4
    assert not np.any(tensor[1,1])  # identically zero temporal T projection, even before averaging
    axis = 2*np.pi*np.fft.fftfreq(n)
    gtime = axis
    ftime = axis + np.pi/n
    modes = np.array(list(product(axis, repeat=3)))
    masses = [-1/5800., -1/6000., 0.]
    answer = np.zeros((3,3,2), dtype=complex)
    for block in range(0,n**3,128):
        qxyz = modes[block:block+128]
        shape=(len(qxyz), n, 4)
        q = np.empty(shape)
        q[:,:,0] = gtime
        q[:,:,1:] = qxyz[:,None,:]
        h = 2*np.sin(q/2)
        c = np.cos(q/2)
        length = np.sum(h*h,axis=-1)
        nonzero = length>0
        length[~nonzero]=1
        def edge_to_plane(a,b):
            v = np.zeros_like(h)
            v[:,:,b] = h[:,:,a]
            v[:,:,a] = -h[:,:,b]
            return v*(c[:,:,a]*c[:,:,b])[:,:,None]
        verts = np.stack([edge_to_plane(a,b) for a,b in planes],axis=2)
        source = np.stack([edge_to_plane(a,b) for a,b in magnetic],axis=2)
        Q = np.einsum('bnpi,bnri->bnpr',verts,source)/length[:,:,None,None]
        Q[~nonzero] = np.array([[float(p==r)/3 for r in magnetic] for p in planes])
        def gauge(time):
            return np.einsum('n,bnpr->bpr',np.exp(1j*time*gtime),Q)/n
        current = gauge(t)
        difference = (gauge(t+1)-gauge(t-1))/2
        k = -q.copy()
        k[:,:,0]=ftime
        s = np.sin(k)
        W = np.sum(1-np.cos(k),axis=-1)
        for mindex,m in enumerate(masses):
            D=(W+m)**2+np.sum(s*s,axis=-1)
            G=np.concatenate([(W+m)[:,:,None],-1j*s],axis=-1)/D[:,:,None]
            def fermion(time):
                return np.einsum('n,bnv->bv',np.exp(1j*time*ftime),G)/n
            now=fermion(t)
            deriv=(fermion(t+1)-fermion(t-1))/2
            both=np.einsum('bpr,bv->prv',current,deriv)+np.einsum('bpr,bv->prv',difference,now)
            loc=np.einsum('bpr,bv->prv',current,now)
            answer[mindex,:2]+=np.einsum('orvij,ijv->or',tensor[:2],both)/n**3
            answer[mindex,2]+=np.einsum('rvij,ijv->r',tensor[2],loc)/n**3
    assert np.max(abs(answer.imag)) < 1e-18
    A=answer.real
    assert A[0,0,1]<-1.50e-12 and A[1,0,1]>2.29e-12
    assert np.all(A[:,1,0]<-1e-8) and np.all(A[:,2,1]>6e-7)
    b=A[2,0,1]/A[2,2,1]
    assert 0.00017010 < b < 0.00017014
    print('Temporal S at the two bracket endpoints',A[:2,0,1])
    print('Full grid, normalized Ward mass at zero',b)


if __name__ == '__main__':
    compute()
