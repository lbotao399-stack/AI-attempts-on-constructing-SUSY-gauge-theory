#!/usr/bin/env python3
"""Dense actual 2³x6 overlap: pseudofermion conditional moments and exact-kernel split.
Fixed-link checks, not gauge averaging. All-axis AP chiral toron has analytic eight zero modes.
"""
import os,sys,math,importlib.util
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from scipy.linalg import qr
from pathlib import Path
root=Path(__file__).resolve().parent;sys.argv=['check','--shape','2,2,2,6']
s=importlib.util.spec_from_file_location('pilot',root/'pilot_overlap_gauge_neutral_v2.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m)

def moment_check(singular,a,b,rng,samples=60000):
 # Gaussian coordinate magnitudes^2 are iid exponential(1). E exp(-Σ (r−1) e)=∏1/r.
 Aa=a*a+(1-a*a)*singular**2;Ab=b*b+(1-b*b)*singular**2;r=(Ab/Aa)**.25
 logmean=-np.log(r).sum();logrel=(2*np.log(r)-np.log(2*r-1)).sum();var=float(np.expm1(logrel));bound=float(len(r)*(np.sqrt(b/a)-1)**2) if a else np.inf
 accum=[]
 for i in range(0,samples,1000):
  e=rng.exponential(size=(min(1000,samples-i),len(r)));accum.extend(np.exp(-(e@(r-1))-logmean))
 x=np.array(accum);se=np.sqrt(var/samples);z=(x.mean()-1)/se if se else 0
 assert abs(z)<6,(z,x.mean(),var)
 print('conditional moment',dict(a=a,b=b,modes=len(r),log_exact_mean=float(logmean),relative_variance=var,log_relative_variance=float(logrel),universal_log_var_bound=bound,gaussian_trials=samples,normalized_sample_mean=float(x.mean()),normalized_sample_var=float(x.var(ddof=1)),mean_z=float(z)),flush=True)
 return logmean

# Actual archived U with ξ=0 topological charge, previously recorded gauge pilot.
with np.load(root/'pilot_overlap_2226_v2.npz',allow_pickle=False) as data:
 keys=[(tuple(k[:4]),int(k[4])) for k in data['chain0_lkeys']];U=dict(zip(keys,data['chain0_all_sample_U'][0]));D,*_=m.build(U)
sv=np.linalg.svd(D,compute_uv=False);assert min(sv)>.9
rng=np.random.default_rng(3098)
for a,b in ((.75,.8),(.4,.5),(0.,.1)):
 e=moment_check(sv,a,b,rng)
 direct=m.logpf(D,a)-m.logpf(D,b);assert abs(direct-e)<1e-10,(direct,e)
print('actual archived link: positive and zero-mass determinant ratios agree with dense Pf-log target',flush=True)

# Analytic toron: U_mu = exp[-iπσ3/(2L_mu)] so charged adjoint + branch sees p_mu=+π/L_mu
# shifted to zero for every axis, and conjugate branch similarly. Four spin each => 8 kernel
# coordinates. No other mode has all shifted p zero. P=I, strict gauge support; index zero.
U={}
for x,mu in m.lkeys:
 t=-np.pi/(2*m.SHAPE[mu]);U[x,mu]=np.cos(t)*m.I2+1j*np.sin(t)*m.S[2]
assert max(np.linalg.norm(p-m.I2,2) for p in m.plaqs(U).values())<1e-12
D,gap,gw,skew,nu=m.build(U);assert nu==0
A=m.C@D;Ah=D.conj().T@D;val,Q=np.linalg.eigh(Ah)
assert np.sum(abs(val)<1e-12)==8 and val[8]>.04,(val[:10],nu)
V0=Q[:,:8];V1=Q[:,8:];orient=np.linalg.det(Q);assert abs(abs(orient)-1)<1e-9
assert np.linalg.norm(A@V0)<1e-12
# Select well-conditioned local coordinate rows that fully span the eight zero modes.
_,_,piv=qr(V0.T,pivoting=True);inds=piv[:8];R=np.eye(m.N,dtype=complex)[inds];read=np.linalg.det(R@V0);assert abs(read)>1e-10
hi=V1.T@A@V1;assert np.max(abs(hi+hi.T))<1e-11
pfhi=m.pfaff(hi);assert abs(pfhi)>1e-90
# dλ=det(Q)^-1 dξ, first eight coordinates zero-mode directions; Pf of complement.
lowhi=read*pfhi/orient
B=np.block([[A,R.T],[-R,np.zeros((8,8))]]);border=m.pfaff(B) # (-1)^(8*7/2)=+1
err=abs(border-lowhi)/abs(lowhi);assert err<1e-7,(border,lowhi,err)
Rswap=R.copy();Rswap[[0,1]]=Rswap[[1,0]];Bswap=np.block([[A,Rswap.T],[-Rswap,np.zeros((8,8))]]);swap=m.pfaff(Bswap);assert abs(swap+border)/abs(border)<1e-7
# Lower words must vanish analytically by zero-mode saturation, numerically inspect 6 rows.
R6=R[:6];B6=np.block([[A,R6.T],[-R6,np.zeros((6,6))]]);raw6=-m.pfaff(B6) # (-1)^15
assert abs(raw6)/abs(border)<1e-8
b=.8;svh=np.sqrt(val[8:]);pm=np.exp(m.logpf(D,b));high0=float(np.exp(np.log(svh).sum()/2));highb=float(np.exp(np.log(b*b+(1-b*b)*svh**2).sum()/4))
assert abs(pm/(b**4*highb)-1)<1e-8
assert abs(abs(pfhi)/high0-1)<1e-8
assert abs(abs(border/pm)-abs(read)*high0/(b**4*highb))/abs(border/pm)<1e-7
print('actual AP toron:',dict(nu=nu,analytic_kernel=8,max_kernel_eigenvalue=float(np.max(abs(val[:8]))),min_high_singular=float(svh[0]),Hgap=gap,selected_coordinate_rows=inds.tolist(),raw8_real=float(border.real),raw8_imag=float(border.imag),lowhi_relative_error=float(err),six_to_eight_ratio=float(abs(raw6/border)),low_read_determinant_abs=float(abs(read)),massive_bridge_pf=float(pm),saturated_8_over_massive_abs=float(abs(border/pm))),flush=True)
# High-subspace ratio at zero is finite. Choose b=.1 to avoid astronomical variance.
e=moment_check(svh,0.,.1,rng);expected=np.log(svh).sum()/2-np.log(.01+.99*svh**2).sum()/4;assert abs(e-expected)<1e-10
print('PASS dense actual toron low/high split, orientation, conditional high ratio at zero; no gauge average',flush=True)
