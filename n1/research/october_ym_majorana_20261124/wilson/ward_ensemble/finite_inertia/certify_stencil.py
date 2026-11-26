"""Dyadic approximation of the thermal Wilson even-site Schur matrix with an exact norm bound."""
from itertools import product
import numpy as np
from ward_sample import G5, PROJECTORS
from wilson_gauge import geometry


def adjoint_numerators(links):
    p = np.asarray(links, dtype=object)
    w = p[:,:,0]
    v = p[:,:,1:]
    squared = np.sum(p*p, axis=-1)
    if not np.all(squared>0):
        raise ValueError('Zero quaternion')
    rot = 2*v[:,:,:,None]*v[:,:,None,:]
    for axis in range(3):
        rot[:,:,axis,axis] += 2*w*w-squared
        j,k = (axis+1)%3, (axis+2)%3
        rot[:,:,j,k] -= 2*w*v[:,:,axis]
        rot[:,:,k,j] += 2*w*v[:,:,axis]
    return rot,squared


def matrix(links, side, mass, bits=25):
    """Normalize each integer quaternion exactly; round only two-hop color matrices."""
    coords, forward, backward = geometry(side)
    rotation, denom = adjoint_numerators(links)
    even = np.flatnonzero(coords.sum(axis=1)%2==0)
    label=np.full(len(coords),-1,dtype=int); label[even]=np.arange(len(even))
    rotations=[];denominators=[];walk=[]
    for axis in range(4):
        plus=rotation[:,axis].copy()
        if axis==0:plus[coords[:,0]==side-1] *= -1
        rotations.extend((plus,plus[backward[:,axis]].transpose(0,2,1)))
        denominators.extend((denom[:,axis],denom[backward[:,axis],axis]))
        walk.extend((forward[:,axis],backward[:,axis]))
    n=len(even); h=np.zeros((12*n,12*n),dtype=np.complex128,order='F')
    blocks=h.T.reshape(n,12,n,12).transpose(2,3,0,1)
    idx=label[even];blocks[idx,:,idx,:]=float((4+mass)**2)*np.kron(G5,np.eye(3))
    assert ((4+mass)**2 * (1<<(bits+2))).denominator == 1
    for i,j in product(range(8),repeat=2):
        if j==(i^1):continue
        middle=walk[i][even]; end=label[walk[j][middle]]
        num=rotations[i][even] @ rotations[j][middle]
        div=(denominators[i][even]*denominators[j][middle])[:,None,None]
        rounded=(np.sign(num)*((np.abs(num)*(1<<(bits+1))+div)//(2*div))).astype(np.int64)
        color=rounded.astype(float)/(1<<bits)
        spin=G5 @ PROJECTORS[i] @ PROJECTORS[j]
        blocks[idx,:,end,:]-=np.einsum('st,xij->xsitj',spin,color).reshape(n,12,12)
    for start in range(0,len(h),64):
        sl=slice(start,start+64)
        if not np.array_equal(h[sl,:],h[:,sl].conj().T):raise ArithmeticError('Dyadic matrix is not Hermitian')
    return h
