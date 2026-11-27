import numpy as np
from itertools import product
from math import pi
N=9; mass=1/216
ns=np.array(list(product(range(N),repeat=4)),dtype=float)
alias=np.array(list(product(range(3),repeat=4)))
def symbol(shift):
    p=2*pi/(3*N)*(ns[:,None,:]+np.array([shift,0,0,0])+N*alias[None,:,:])
    w2=np.prod(((1+2*np.cos(p))/3)**2,axis=-1)
    A=mass+np.sum(1-np.cos(p),axis=-1)
    s=np.sin(p); H=A*A+np.sum(s*s,axis=-1)
    a=np.sum(w2*A/H,axis=-1); b=np.sum((w2/H)[...,None]*s,axis=1)
    J=(1+a)**2+np.sum(b*b,axis=1)
    return (3*np.column_stack((1+a,1j*b))/J[:,None]).reshape((N,)*4+(5,))
def moments(sym,shift,axis):
    raw=np.arange(N); shortest=(raw+N//2)%N-N//2
    winding=(shortest-raw)//N
    phase=np.exp(-2j*pi*shift*raw/N)
    lift=(-1.)**winding if shift else np.ones(N)
    P=(phase*lift).reshape((N,1,1,1,1))
    K=np.fft.fftn(sym,axes=(0,1,2,3))/N**4*P
    R=shortest.reshape(tuple(N if d==axis else 1 for d in range(5)))
    out=(K[...,0].sum(),(K*R)[...,axis+1].sum())
    axes=tuple(0 if d!=axis else slice(None) for d in range(4))
    s=sym[axes]; k=2*pi/N*(raw+(shift if axis==0 else 0))
    # Independent contraction onto the p_transverse=0 clean slice only
    # unavailable for non-temporal axis when the transverse time is AP.
    if axis==0:
        direct=np.exp(-1j*shortest[:,None]*k[None,:])@s/N
        assert np.max(abs(np.array(out)-[direct[:,0].sum(),(direct[:,1]*shortest).sum()]))<1e-12
    return out
def reconstruct(sym,shift):
    raw=np.arange(N); shortest=(raw+N//2)%N-N//2
    tf=np.exp(-2j*pi*shift*shortest/N)
    K=np.fft.fftn(sym,axes=(0,1,2,3))/N**4
    K=K[np.ix_(*(shortest%N,)*4)]*tf[:,None,None,None,None]
    recovered=np.fft.ifftn((K/tf[:,None,None,None,None])[np.ix_(*(np.argsort(shortest%N),)*4)],axes=(0,1,2,3))*N**4
    assert np.max(abs(recovered-sym))<1e-12
for shift in (0.5,0):
    sym=symbol(shift); reconstruct(sym,shift)
    m,z=moments(sym,shift,0)
    assert abs(m.imag)<1e-12 and abs(z.imag)<1e-12
    print(f'twist={shift}: scalar={m.real:.15g}, temporal_moment={z.real:.15g}, ratio={m.real/z.real:.15g}')
