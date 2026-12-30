#!/usr/bin/env python3
"""Numerical reversibility and covariance checks for actual toron proposal maps.
Algebraic detailed balance is separate and exact in SU(2); floating tests only.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import importlib.util,numpy as np
p=Path(__file__).resolve().parent/'pilot_overlap_sparse_positive_bridge_seam.py';s=importlib.util.spec_from_file_location('seam',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
rng=np.random.default_rng(1031);geo=m.Geometry((4,4,4,4));maxerrs={k:0. for k in ['seam_inverse','tree_unchanged','axis_unchanged','axis_covariance','seam_covariance','weighted_density_ratio','coherent_inverse','flat_plaquette']};count=0
for angle in (.1,.37,.72):
 U=np.array([(np.cos(angle*(nu+1)/4)*m.I2+1j*np.sin(angle*(nu+1)/4)*m.S[2])@m.rand_r(rng,.00019) for x,nu in geo.lkeys]);V=np.array([m.rand_r(rng,.0001) for _ in geo.pkeys]);frames={x:m.haar(rng) for x in geo.sites}
 def gauge(U):return np.array([frames[x]@U[j]@m.dag(frames[geo.nb(x,nu)]) for j,(x,nu) in enumerate(geo.lkeys)])
 Ug=gauge(U);Vg=np.array([frames[x]@V[j]@m.dag(frames[x]) for j,(x,a,b) in enumerate(geo.pkeys)])
 for mu in range(4):
  axis=m.root_axis(geo,U,mu);axisg=m.root_axis(geo,Ug,mu);theta=.23;R=np.cos(theta)*m.I2+1j*np.sin(theta)*np.einsum('a,aij->ij',axis,m.S);Rg=np.cos(theta)*m.I2+1j*np.sin(theta)*np.einsum('a,aij->ij',axisg,m.S)
  UU=m.seam_update(geo,U,mu,R);Uback=m.seam_update(geo,UU,mu,m.dag(R));UUg=m.seam_update(geo,Ug,mu,Rg)
  ax2=m.root_axis(geo,UU,mu);y=(1,0,2,3);a=m.tree_transport(geo,U,y);b=m.tree_transport(geo,UU,y)
  maxerrs['seam_inverse']=max(maxerrs['seam_inverse'],float(np.max(abs(Uback-U))))
  maxerrs['axis_unchanged']=max(maxerrs['axis_unchanged'],float(np.max(abs(ax2-axis))))
  maxerrs['tree_unchanged']=max(maxerrs['tree_unchanged'],float(np.max(abs(a-b))))
  maxerrs['axis_covariance']=max(maxerrs['axis_covariance'],float(np.max(abs(Rg-frames[(0,0,0,0)]@R@m.dag(frames[(0,0,0,0)])))))
  maxerrs['seam_covariance']=max(maxerrs['seam_covariance'],float(np.max(abs(UUg-gauge(UU)))))
  def log(U,V):return sum(m.logplaquette(p,v,6) for p,v in zip(geo.all_faces(U),V))
  q1=log(UU,V)-log(U,V);q2=log(UUg,Vg)-log(Ug,Vg);assert np.isfinite(q1) and np.isfinite(q2)
  maxerrs['weighted_density_ratio']=max(maxerrs['weighted_density_ratio'],abs(q1-q2))
  coherent=U.copy()
  for j,(x,nu) in enumerate(geo.lkeys):
   if nu==mu:coherent[j]=m.renorm(U[j]@R)
  for j,(x,nu) in enumerate(geo.lkeys):
   if nu==mu:coherent[j]=m.renorm(coherent[j]@m.dag(R))
  maxerrs['coherent_inverse']=max(maxerrs['coherent_inverse'],float(np.max(abs(coherent-U))))
  flat=np.array([np.cos(angle*(nu+1)/4)*m.I2+1j*np.sin(angle*(nu+1)/4)*m.S[2] for x,nu in geo.lkeys]);flat2=m.seam_update(geo,flat,mu,np.cos(theta)*m.I2+1j*np.sin(theta)*m.S[2]);maxerrs['flat_plaquette']=max(maxerrs['flat_plaquette'],float(np.max(abs(geo.all_faces(flat2)-m.I2))))
  count+=8
assert maxerrs['weighted_density_ratio']<1e-8 and max(v for k,v in maxerrs.items() if k!='weighted_density_ratio')<1e-11
print('PASS',count,'coherent/seam inverse, unchanged axis/tree, gauge covariance, weight and flat-plaquette checks;',maxerrs)
