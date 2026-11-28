import argparse,json,sys
from pathlib import Path
from hashlib import sha256
import numpy as np
ap=argparse.ArgumentParser();ap.add_argument('native',type=Path);ap.add_argument('archive',type=Path)
a=ap.parse_args()
def has(p,h):assert sha256(p.read_bytes()).hexdigest()==h
has(a.native/'ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d')
has(a.native/'wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')
has(a.archive,'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049')
sys.path.insert(0,str(a.native.resolve()))
from ward_sample import GAMMA
from wilson_gauge import adjoint,curvature,inv,PLANES
I=np.eye(4); C=GAMMA[0]@GAMMA[2]
S=GAMMA[0]@GAMMA[1]; signs=(-1,-1,1,1)
assert np.array_equal(S.T@C@S,C) and np.linalg.det(S)==1
for i in range(4):assert np.array_equal(S@GAMMA[i]@S.conj().T,signs[i]*GAMMA[i])
N=6;vol=N**4;x=np.indices((N,)*4).reshape(4,-1).T; ii=np.arange(vol)
def canon(coords):
 y=coords.copy(); q,r=np.divmod(y[:,0],N); y[:,0]=r; y[:,1]+=q
 return np.ravel_multi_index((y%N).T,(N,)*4),1-2*(q%2)
def shift(k,s):
 y=x.copy();y[:,k]+=s;return canon(y)
forward,ps=np.stack([shift(k,1) for k in range(4)]).transpose(1,2,0)
backward,ms=np.stack([shift(k,-1) for k in range(4)]).transpose(1,2,0)
R,phase=canon(x*np.array(signs))
assert np.array_equal(R[R],ii) and np.all(phase[R]*phase==1)
assert np.all(phase[x[:,0]==0]==1) and np.all(phase[x[:,0]==3]==-1)
for k,s in enumerate(signs):
 assert np.array_equal(R[forward[:,k]],(forward if s==1 else backward)[R,k])
 assert np.array_equal(phase*ps[:,k]*phase[forward[:,k]],(ps if s==1 else ms)[R,k])
def reflect(U):
 return np.stack([(U[R,k] if s==1 else inv(U[R[forward[:,k]],k])) for k,s in enumerate(signs)],axis=1)
def D(U,v,m):
 rot=adjoint(U)
 out=(4+m)*v.astype(complex,copy=True)
 for k in range(4):
  q=np.einsum('st,xij,xtj->xsi',(I-GAMMA[k])/2,rot[:,k],v[forward[:,k]])
  p=np.einsum('st,xji,xtj->xsi',(I+GAMMA[k])/2,rot[backward[:,k],k],v[backward[:,k]])
  out-=q*ps[:,k,None,None]+p*ms[:,k,None,None]
 return out
def spinreflect(z):return np.einsum('st,xtc->xsc',S,z[R])*phase[:,None,None]
v=((np.arange(vol*12).reshape(vol,4,3)%17)-8)+1j*((np.arange(vol*12).reshape(vol,4,3)%11)-5)
m=-1/5184
def actual_check(U):
 UR=reflect(U); assert np.array_equal(reflect(UR),U)
 F,W=curvature(U,(x,forward,backward)); FR,WR=curvature(UR,(x,forward,backward))
 clover=float(np.max(np.abs(FR-F[R]*np.array([signs[k]*signs[j] for k,j in PLANES])[None,:,None])))
 err=float(np.max(np.abs(D(UR,spinreflect(v),m)-spinreflect(D(U,v,m)))))
 assert err<2e-11 and clover<2e-12 and abs(W-WR)<2e-10
 bad=lambda z:np.einsum("st,xtc->xsc",S,z[R])
 wrong=float(np.max(np.abs(D(UR,bad(v),m)-bad(D(U,v,m)))))
 assert wrong>1
 return dict(covariance_sup=err,clover_sup=clover,Wilson_abs_delta=float(abs(W-WR)),omit_AP_phase_rejected_sup=wrong)
archive=np.load(a.archive,allow_pickle=False).reshape(vol,4,4)
check=actual_check(archive)
# Actual raw uniform pulses, so p_sp=0 72-dimensional block suffices for literal t3.
h=2.**-30;c=(1-h*h)/(1+h*h);ell=2*h/(1+h*h)
U=np.zeros((vol,4,4));U[:,:,0]=1
for t,sign in ((0,1),(3,-1)):
 U[x[:,0]==t,1]=[c,ell,0,0];U[x[:,0]==t,2]=[c,0,sign*ell,0]
def raw(U):
 ft,_=curvature(U,(x,forward,backward))
 f=ft.reshape(N,-1,6,3)[:,0]
 assert np.array_equal(ft.reshape(N,-1,6,3),np.repeat(f[:,None],216,axis=1))
 B=np.array([GAMMA[k]@GAMMA[j] for k,j in PLANES])
 basis=np.eye(72).reshape(N,4,3,72)
 M=[]
 for j in range(72):
  v=np.repeat(basis[:,:,:,j],216,axis=0)
  dv=D(U,v,m)
  M.append(dv[::216].reshape(72))
 mat=np.array(M).T
 inv3=np.linalg.solve(mat,np.eye(72)[:,:12])[36:48].reshape(4,3,4,3)
 F0=np.einsum('pi,pab->iab',f[0,3:],B[3:])
 F3=np.einsum('pi,pab->iab',f[3,3:],B[3:])
 raw=-np.trace(GAMMA[0]@np.einsum('iab,bigj,jgd->ad',F3,inv3,F0))
 return raw/np.linalg.norm(f[0,3:])**2
neg0,neg1=raw(U),raw(reflect(U))
assert abs(neg0-neg1)<2e-12 and neg0.real<-1.99 and max(abs(neg0.imag),abs(neg1.imag))<1e-12
print(json.dumps(dict(archived_field_check=check,odd_screw_archived_mass='-1/5184',all_links_exact_AP_geometry=True,negative_pulse_ratios=[float(neg0.real),float(neg1.real)],full_N6_factor=False)))
