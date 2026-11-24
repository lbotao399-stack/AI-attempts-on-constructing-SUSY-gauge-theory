"""Exchange and tadpole contribution on the clover-contracted separated gluino line."""
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path

import numpy as np

ward=run_path(str(Path(__file__).with_name('ward_matrix.py')))


def self_energy(p, q, delta):
    b=np.sin(p+q)
    w=np.sum(1-np.cos(p+q),axis=1)
    den=w*w+np.sum(b*b,axis=1)
    c=np.cos(2*p+q)
    s=np.sin(2*p+q)
    scalar=.5*np.cos(p).sum()-np.sum((-w[:,None]*c+s*b),axis=1)/den
    vector=-.5*np.sin(p)-(w[:,None]*s+(c-3)*b)/den[:,None]
    return 2*np.sum(scalar*delta), 2*np.sum(vector*delta[:,None],axis=0)


def calculate(n,t):
    modes=np.array(list(product(range(n),repeat=4)))[1:]
    q=2*np.pi*modes/n
    delta=1/(n**4*np.sum(4*np.sin(q/2)**2,axis=1))
    c0,v0=self_energy(np.zeros(4),q,delta)
    wq=np.sum(1-np.cos(q),axis=1)
    dq=wq*wq+np.sum(np.sin(q)**2,axis=1)
    exact_c0=2*np.sum((1/(2*wq)+2/dq)/n**4)
    np.testing.assert_allclose(c0,exact_c0,rtol=5e-14)
    np.testing.assert_allclose(v0,0,atol=1e-16)
    kt,parts=ward['parts'](n,t)
    out=np.zeros((3,2),dtype=complex)
    for (mat,real,s2,_),sp in zip(parts,combinations_with_replacement(range(n//2+1),3)):
        values=[]
        for j in range(n):
            p=np.concatenate(([(2*j+1)*np.pi/n],-2*np.pi*np.array(sp)/n))
            sigma,v=self_energy(p,q,delta)
            a=np.sin(p);w=real[j];den=w*w+s2[j];av=a@v
            ds=-(sigma*(w*w-s2[j])+2*w*av)/den**2
            dv=(2*w*sigma*a+2*av*a-den*v)/den**2
            values.append([ds,*(1j*dv)])
        ksum=kt@np.array(values)
        for j in range(2): out[j]+=mat[j,:,:,0]@ksum[1]+mat[j,:,:,1]@ksum[0]
        out[2]+=mat[2,:,:,0]@ksum[0]
    assert np.max(abs(out.imag))<1e-13
    response=out.real.T
    assert response[1,1]==0
    free=ward['matrix'](n,t,0.)
    z,b=ward['fit'](free)
    db=(response[1,0]+z*response[1,1]-b*response[1,2])/free[1,2]
    return c0,db

if __name__=='__main__':
    for n,t in [(5,2),(8,3),(12,5)]:
        c,db=calculate(n,t)
        print(n,t,'zero-external-momentum subgraph',c,'projected mass contribution',db)
