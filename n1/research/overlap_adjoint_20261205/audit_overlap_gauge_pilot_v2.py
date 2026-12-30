#!/usr/bin/env python3
"""Independent finite implementation cross-checks against original dense assembly."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import importlib.util, numpy as np
from pathlib import Path

def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
old=load('old',Path(__file__).with_name('pilot_overlap_gauge_neutral.py'));new=load('new',Path(__file__).with_name('pilot_overlap_gauge_neutral_v2.py'))
rng=np.random.default_rng(826)
for case in range(3):
    U={k:new.rand_r(rng,.0002) for k in new.lkeys}; Z={k:new.rand_r(rng,.0002) for k in new.pkeys}; P=new.plaqs(U)
    d0,*_=old.build(U);d1,*_=new.build(U);err=np.max(abs(d0-d1));assert err<1e-12
    # Reconstructed clover row convention and exact geometric covariance under arbitrary local frames.
    M={x:new.haar(rng) for x in new.sites}
    Ug={(x,mu):M[x]@U[x,mu]@new.dagger(M[new.nb(x,mu)]) for x,mu in new.lkeys}
    Zg={k:M[k[0]]@Z[k]@new.dagger(M[k[0]]) for k in new.pkeys}; Pg=new.plaqs(Ug)
    Cg,*_=new.build(Ug)
    T=np.zeros((new.N,new.N),complex)
    for x in new.sites:
        j=12*new.idx[x];T[j:j+12,j:j+12]=np.kron(np.eye(4),new.adj(M[x]))
    cov=np.max(abs(Cg-T@d1@T.T));assert cov<2e-11
    gaugeerr=abs(new.gauge_log(P,Z,6)-new.gauge_log(Pg,Zg,6));assert gaugeerr<2e-6
    a=(0,0,0,0);b=(0,0,0,1);R=new.rows(U,a,6);S=new.rows(U,b,6);Rg=new.rows(Ug,a,6);Sg=new.rows(Ug,b,6)
    assert np.max(abs(Rg@T-R))<1e-13 and np.max(abs(Sg@T-S))<1e-13
    F=R@(-np.linalg.solve(d1,new.Ci)+new.Ci)@S.T;Fg=Rg@(-np.linalg.solve(Cg,new.Ci)+new.Ci)@Sg.T
    ferr=np.max(abs(Fg-F));assert ferr<1e-17
    print('case',case,'D-assembly',err,'gauge D',cov,'augmented log density',gaugeerr,'all centered row gauge covariance',ferr,flush=True)
# Exact support inequality: every accepted pair f(V)f(P^-1 V)>0 implies norm(1-P)<1/120.
# Numerical boundary checks against independent trace convention and inversion.
for theta in [0,.001,.004,1/240,.005,.009]:
    u=np.cos(theta)*new.I2+1j*np.sin(theta)*new.S[0];x=new.logf(u);d=np.linalg.norm(u-new.I2,2)**2;t=1-240**2*d;y=-1/t if t>0 else -np.inf
    assert (np.isinf(x) and np.isinf(y)) or (np.isfinite(x) and np.isfinite(y) and abs(x-y)<1e-9*max(1.,abs(y)))
print('PASS support and orientation / centered row audit')
