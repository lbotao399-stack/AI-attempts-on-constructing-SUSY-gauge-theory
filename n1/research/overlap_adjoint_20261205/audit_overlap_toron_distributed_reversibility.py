#!/usr/bin/env python3
"""Audit gauge-equivariant layer-axis toron update; mathematical Haar proof separate."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import importlib.util,numpy as np
p=Path(__file__).resolve().parent/'pilot_overlap_sparse_positive_bridge_distributed.py';s=importlib.util.spec_from_file_location('toron',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
rng=np.random.default_rng(3131);geo=m.Geometry((4,4,4,4));maxerr={k:0. for k in ['inverse','axis_fixed','transverse_fixed','gauge_covariance','weighted_log_ratio','flat_plaquette']};n=0
for theta0 in (.1,.37,.72):
 U=np.array([(np.cos(theta0*(mu+1)/4)*m.I2+1j*np.sin(theta0*(mu+1)/4)*m.S[2])@m.rand_r(rng,.00019) for x,mu in geo.lkeys]);V=np.array([m.rand_r(rng,.0001) for _ in geo.pkeys]);frames={x:m.haar(rng) for x in geo.sites}
 def gauge(U):return np.array([frames[x]@U[i]@m.dag(frames[geo.nb(x,mu)]) for i,(x,mu) in enumerate(geo.lkeys)])
 Ug=gauge(U);Vg=np.array([frames[x]@V[i]@m.dag(frames[x]) for i,(x,mu,nu) in enumerate(geo.pkeys)])
 for mu in range(4):
  axes=m.layer_axes(geo,U,mu);ag=m.layer_axes(geo,Ug,mu);assert axes is not None and ag is not None
  theta=.29;UU=m.distributed_update(geo,U,mu,axes,theta);ax2=m.layer_axes(geo,UU,mu);back=m.distributed_update(geo,UU,mu,ax2,-theta);UUg=m.distributed_update(geo,Ug,mu,ag,theta)
  maxerr['inverse']=max(maxerr['inverse'],float(np.max(abs(back-U))))
  maxerr['axis_fixed']=max(maxerr['axis_fixed'],float(np.max(abs(np.array(ax2)-axes))))
  mask=[nu!=mu for x,nu in geo.lkeys];maxerr['transverse_fixed']=max(maxerr['transverse_fixed'],float(np.max(abs(UU[mask]-U[mask]))))
  maxerr['gauge_covariance']=max(maxerr['gauge_covariance'],float(np.max(abs(UUg-gauge(UU)))))
  def log(U,V):return sum(m.logplaquette(p,v,6) for p,v in zip(geo.all_faces(U),V))
  q1=log(UU,V)-log(U,V);q2=log(UUg,Vg)-log(Ug,Vg);assert np.isfinite(q1) and np.isfinite(q2)
  maxerr['weighted_log_ratio']=max(maxerr['weighted_log_ratio'],abs(q1-q2))
  flat=np.array([np.cos(theta0*(nu+1)/4)*m.I2+1j*np.sin(theta0*(nu+1)/4)*m.S[2] for x,nu in geo.lkeys]);f2=m.distributed_update(geo,flat,mu,m.layer_axes(geo,flat,mu),theta);maxerr['flat_plaquette']=max(maxerr['flat_plaquette'],float(np.max(abs(geo.all_faces(f2)-m.I2))))
  n+=6
assert maxerr['weighted_log_ratio']<1e-8 and max(v for k,v in maxerr.items() if k!='weighted_log_ratio')<1e-11
print('PASS',n,'distributed inverse, unchanged axis/transverse, gauge covariance, weight and flat plaquette checks',maxerr)
