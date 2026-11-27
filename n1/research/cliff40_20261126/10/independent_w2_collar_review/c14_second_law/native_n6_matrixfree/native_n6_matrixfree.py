import sys, hashlib, json, time, importlib.util
from pathlib import Path
import numpy as np
from scipy.linalg import qr, svdvals
B=Path(sys.argv[1]); fw=B/'wilson_gauge.py'; f=B/'start-700050.npy'
assert hashlib.sha256(fw.read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sp=importlib.util.spec_from_file_location('wilson_gauge',fw); m=importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
raw=np.load(f,allow_pickle=False)
digest=hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()
assert digest=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
N=6; V=N**3; k=2592/20735; b=1-6*k; beta=8
coords,fwd,_=m.geometry(N); sel=np.flatnonzero(coords[:,0]==0)
U=raw[sel,1:]; assert U.shape==(V,3,4)
ix=np.full(len(coords),-1); ix[sel]=np.arange(V); nxt=ix[fwd[sel,1:]]; assert np.min(nxt)>=0
prv=np.argsort(nxt,axis=0)
assert np.array_equal(nxt[prv,np.arange(3)],np.arange(V)[:,None]+np.zeros((1,3),int))
P=np.array(([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])); ep=np.array([[0,1],[-1,0]])
C=ep@P; Cd=C.conj().transpose(0,2,1)
tail=np.flatnonzero(np.all(coords[sel,1:]==(3,0,0),axis=1)); assert tail.size==1
moves=((0,0,1),(int(tail[0]),1,2))
def weights(u):
 return np.array([m.mul(m.mul(m.mul(u[:,i],u[nxt[:,i],j]),m.inv(u[nxt[:,j],i])),m.inv(u[:,j]))[:,0] for i,j in ((0,1),(0,2),(1,2))])
def mk(u):
 RR=m.adjoint(u)
 Back=np.stack([RR[prv[:,i],i].transpose(0,2,1) for i in range(3)],axis=1)
 def iterate(v):
  v=v.reshape(2,2,V,3,-1)
  out=np.zeros_like(v)
  for i in range(3):
   up=np.einsum('xab,hsxbk->hsxak',RR[:,i],v[:,:,nxt[:,i]],optimize=False)
   dn=np.einsum('xab,hsxbk->hsxak',Back[:,i],v[:,:,prv[:,i]],optimize=False)
   out+=k*(up+dn)
   d=up-dn
   out[0]-=1j*k*np.einsum('st,txak->sxak',Cd[i],d[1],optimize=False)
   out[1]+=1j*k*np.einsum('st,txak->sxak',C[i],d[0],optimize=False)
  return out.reshape(12*V,-1)
 return iterate
def rotate(x):
 return np.concatenate((x[6*V:],-x[:6*V]),axis=0)
# K=R Q; solve KX=RP; Delta Q=R^-1 Delta K.
idx=sorted({h*6*V+s*3*V+3*x+c for a,i,_ in moves for x in [a,nxt[a,i]] for h in range(2) for s in range(2) for c in range(3)})
assert len(idx)==48
t=time.monotonic()
rhs=np.eye(12*V)[:,idx].astype(complex); rr=rotate(rhs)
it=mk(U); y=rr.copy(); X=y.copy()
for _ in range(84):
 y=it(y); X+=y
G=X[idx]
resfull=(X-it(X))-rr
res=float(np.linalg.norm(resfull,'fro'))
w0=weights(U); base_w=8*(w0.sum()-3*V)
assert abs(base_w-8*(581.5455791747397-3*V))<1e-10
base_gauss=3.57760281472234 # archived numeric anchor, not recertified
records=[]
for a in (0,1):
 for d in (0,1):
  uu=U.copy()
  for use,(x,i,h) in zip((a,d),moves):
   if use: uu[x,i]=m.mul(np.eye(4)[h],uu[x,i])
  assert np.max(abs(np.linalg.norm(uu,axis=2)-1))<1e-13
  delta=rotate(mk(uu)(rhs)-it(rhs))
  assert np.count_nonzero(delta[np.setdiff1d(np.arange(12*V),idx)])==0
  E=delta[idx]; K=np.eye(len(idx))+np.einsum('ik,kj->ij',G,E,optimize=False)
  cert_sv=float(svdvals(K)[-1])
  dd=qr(K,mode='r')[0]
  g=float(.5*np.log(np.abs(np.diag(dd))).sum())
  w=weights(uu); wd=w-w0
  declared=np.flatnonzero(wd)
  delta_v=float(beta*wd.sum())
  norm_e=float(svdvals(E)[0])
  ideal_tail=(6*k)**85/b
  eta=ideal_tail*norm_e/cert_sv
  assert eta<1
  ideal_log_bound=float(-.5*len(idx)*np.log1p(-eta))
  records.append(dict(bits=[a,d],v_changed_ids=declared.tolist(),delta_log_v=delta_v,relative_log_gauss=g,compressed_sigma_min=cert_sv,E_norm=norm_e,trunc_log_envelope_ideal=ideal_log_bound,relative_log_m00=delta_v+g,shifted_log_m00=base_w+base_gauss+delta_v+g))
def rect(key):return records[3][key]-records[1][key]-records[2][key]+records[0][key]
rect_tail=sum(z['trunc_log_envelope_ideal'] for z in records)
print(json.dumps(dict(field_raw_sha256=digest,slice=0,n=N,beta=8,kappa="2592/20735",moves=moves,support=len(idx),powers=84,terms=85,residual_frobenius_binary64=res,trunc_inverse_norm_ideal=(6*k)**85/b,base_log_v=base_w,base_log_gauss_archived_numeric=base_gauss,records=records,rectangle_log_v=rect('delta_log_v'),rectangle_log_gauss=rect('relative_log_gauss'),rectangle_log_full=rect('relative_log_m00'),rectangle_trunc_error_ideal=rect_tail,seconds=time.monotonic()-t),indent=2))
