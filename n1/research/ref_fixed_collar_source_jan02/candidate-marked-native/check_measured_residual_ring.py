import itertools
import numpy as np
rng=np.random.default_rng(20270102)
sign=np.asarray(list(itertools.product((-1,1), repeat=4)))
checks=0
for _ in range(64):
    X=rng.integers(-8,9,(17,4))
    q=float(10**rng.uniform(-3,0.5))
    mode=np.exp(1j*q*(X@sign.T)).mean(1)
    A=np.cos(q*X).prod(1)
    assert np.max(np.abs(mode-A))<1e-12
    assert np.all(np.abs(A-1)<=q*q*(np.abs(X).sum(1))**2/2+1e-13)
    T=rng.normal(size=(len(X),12,12))+1j*rng.normal(size=(len(X),12,12))
    W=rng.normal(size=(len(X),12,12))+1j*rng.normal(size=(len(X),12,12))
    TP=np.einsum('xs,xij->sij',np.exp(1j*q*(X@sign.T)),T)
    WP=np.einsum('xs,xij->sij',np.exp(1j*q*(X@sign.T)),W)
    f=np.einsum('sij,sij->s',TP.conj(),WP).mean()
    z=np.vdot(T.sum(0), W.sum(0))
    b=np.abs(X).sum(1)
    rt=(np.abs(T)*(1+b[:,None,None])**2).sum(0).max()
    rw=(np.abs(W)*(1+b[:,None,None])**2).sum(0).max()
    # Direct Fourier coefficient contraction at the actual difference addresses.
    D=X[:,None,:]-X[None,:,:]
    coef=np.einsum('xij,yij->xy',T.conj(),W)
    avg=np.cos(q*D).prod(2)
    assert np.abs(f-(avg*coef).sum())<1e-9
    assert abs(f-z)<=144*q*q*rt*rw/2+1e-9
    checks+=1
print(f"{checks} independent weighted 12x12 trace sign-grid checks PASS (floating diagnostic; exact proof in note)")
