import numpy as np
from itertools import product
# Literal free half-overlap H symbol, adjoint flat identity, Wilson mass parameter one.
# Physical AP coarse mesh and normalized box alias rows. Floating-point corroboration, not proof.
def data(R,p,mu,box,kappa):
    r=np.asarray(list(product(range(-R//2,R-R//2),repeat=4)))
    q=(p[None,:]+2*np.pi*r)/R
    w=np.sum(1-np.cos(q),axis=1)-1
    h2=.5*(1+w/np.sqrt(w*w+np.sum(np.sin(q)**2,axis=1)))
    filt=np.prod(np.sinc(R*q/(2*np.pi))/np.sinc(q/(2*np.pi)),axis=1)**(2*box)
    den=h2+mu
    F=kappa*kappa*np.sum(filt/den)
    deriv=kappa*kappa*np.sum(filt/den**2)/(1+F)
    return deriv/R**2
rng=np.random.default_rng(453)
nchecks=0
for R in [2,4,8,16,24]:
    ps=2*np.pi*(rng.integers(-4,4,size=(60,4))+.5)/8
    ps=ps[(np.linalg.norm(ps,axis=1)>1)&(np.linalg.norm(ps,axis=1)<4)]
    for box in [1,2]:
        for kappa in [1/R,1]:
            a=np.array([data(R,p,1e-6/R**2,box,kappa) for p in ps])
            assert np.all(np.isfinite(a)) and a.min()>1e-5 and a.max()<100
            nchecks+=len(a)
            print(f'R={R:2d} box={box} kappa={kappa:.4g} derivative/R² min={a.min():.6g} max={a.max():.6g}')
print(f'PASS: {nchecks} floating-point actual flat symbol annulus cases')
