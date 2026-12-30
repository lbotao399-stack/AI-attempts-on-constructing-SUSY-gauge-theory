"""Exact-analytic first variation of overlap sign at actual flat toron (float evaluation)."""
import bridge as B, anomaly_readers as A,charge_neutral_readers as C, protected_fierz as F
from geodesic_944872 import logcoef,setup
from scipy.sparse import coo_matrix,diags
import numpy as np,itertools,json,time,hashlib
from threadpoolctl import threadpool_limits
from pathlib import Path
def main():
 t=time.monotonic();path='larger_944872.npz';z=np.load(path,allow_pickle=False);g=B.Geometry(tuple(map(int,z['shape'])));sh=np.array(g.shape);N=len(g.sites);sites=np.array(g.sites);h=np.array([.45,1.25,.85,1.35])
 rng=np.random.default_rng(944872);Q=np.array([B.haar(rng) for _ in g.sites]);Qd=Q.conj().transpose(0,2,1)
 ix=np.array([g.idx[x] for x,mu in g.lkeys]);iy=np.array([g.idx[g.nb(x,mu)] for x,mu in g.lkeys]);mus=np.array([mu for x,mu in g.lkeys])
 U0,U1=Qd[ix]@z['U']@Q[iy] # both endpoints, exact original common gauge frame
 Uflat=np.array([np.cos(h[m]/sh[m])*B.I2+1j*np.sin(h[m]/sh[m])*B.S[2] for m in mus])
 assert np.max(abs(U0-Uflat))<2e-15
 th,M=logcoef(U0,U1);Uprime=U0@(1j*th[:,None,None]*M)
 # Original exact adjoint derivative. Real native spin-major representation.
 Rprime=np.einsum('aij,lbji->lab',B.S,Uprime[:,None]@B.S@U0.conj().transpose(0,2,1)[:,None]+U0[:,None]@B.S@Uprime.conj().transpose(0,2,1)[:,None]).real/2
 O=np.einsum('aij,lbji->lab',B.S,Q[:,None]@B.S@Qd[:,None]).real/2
 # Independent sparse derivative, used to audit Fourier convention.
 ii=[];jj=[];vv=[]
 def block(i,j,X):
  r,c=np.nonzero(X);ii.extend(12*i+r);jj.extend(12*j+c);vv.extend(X[r,c])
 for l,(x,m) in enumerate(g.lkeys):
  sig=-1 if x[m]==sh[m]-1 else 1
  block(ix[l],iy[l],sig*np.kron((B.G[m]-B.I4)/2,Rprime[l]));block(iy[l],ix[l],sig*np.kron((-B.G[m]-B.I4)/2,Rprime[l].T))
 Hp=diags(g.ch)@coo_matrix((vv,(ii,jj)),shape=(g.n,g.n)).tocsr()
 assert np.max(abs((Hp-Hp.conj().T).data),initial=0)<1e-15
 f,_=setup(U0,U1);eps=1e-4;delta=(g.H(f(eps))-g.H(f(-eps)))/(2*eps)-Hp;sparse_fd=float(np.max(abs(delta.data),initial=0));assert sparse_fd<2e-9
 # Charge-major basis (charge a, spin i). T converts to native spin-major.
 vp=np.array([1,1j,0])/np.sqrt(2);E=np.column_stack([vp.conj(),[0,0,1],vp]);charges=np.array([-2,0,2])
 T=np.column_stack([np.kron(np.eye(4)[:,i],E[:,a]) for a in range(3) for i in range(4)])
 assert np.max(abs(T.conj().T@T-np.eye(12)))<1e-15
 inds=np.array(list(itertools.product(*(range(n) for n in sh))));mom=(2*inds+1)*np.pi/sh
 Z=mom[:,None,:]+charges[None,:,None]*h[None,None,:]/sh
 sn=np.sin(Z);w=3-np.cos(Z).sum(axis=-1);omega=np.sqrt(w*w+(sn**2).sum(axis=-1))
 H0=F.G5@(w[:,:,:,None] if False else w[:,:,None,None]*B.I4+1j*np.einsum('pam,mij->paij',sn,B.G))
 assert np.max(abs(H0@H0-omega[:,:,None,None]**2*B.I4))<1e-13
 pp=(B.I4+H0/omega[:,:,None,None])/2;pm=B.I4-pp
 D=F.G5@pp+(B.I4-F.G5)/2;Di=np.linalg.inv(D)
 # Forward/backward derivative symbols. FFT normalized by number of sites.
 Rhat=np.fft.fftn(Rprime.reshape(*sh,4,3,3),axes=(0,1,2,3)).reshape(N,4,3,3)/N
 Hat=E.conj().T@Rhat@E;HatT=E.conj().T@Rhat.transpose(0,1,3,2)@E
 gp=F.G5@((B.G-B.I4)/2);gm=F.G5@((-B.G-B.I4)/2)
 def Hcol(q):
  d=np.ravel_multi_index(((inds-inds[q])%sh).T,tuple(sh));rp=Hat[d]*np.exp(1j*mom[q])[None,:,None,None];rm=HatT[d]*np.exp(-1j*mom)[:,:,None,None]
  return np.einsum('pmab,mij->pabij',rp,gp)+np.einsum('pmab,mij->pabij',rm,gm)
 def flatten(x):return x.transpose(0,1,3,2,4).reshape(N,12,12)
 def blockdiag(a):
  out=np.zeros((N,3,4,3,4),complex)
  for i in range(3):out[:,i,:,i,:]=a[:,i]
  return out.reshape(N,12,12)
 Df=blockdiag(Di);gf=np.kron(np.eye(3),F.G5);ci=np.kron(A.CI,np.eye(3));Tc=T.conj().T
 # Audit free Fourier vectors and one arbitrary sparse H' action independently.
 Fp=np.exp(1j*sites@mom.T)/np.sqrt(N);assert np.max(abs(Fp.conj().T@Fp-np.eye(N)))<1e-14
 Hfree=g.H(U0)
 qtest=47;W=(Fp[:,qtest,None,None]*T[None,:,:]).reshape(g.n,12);check=Hfree@W-W@blockdiag(H0)[qtest];assert np.max(abs(check))<2e-14
 rng=np.random.default_rng(601);a=rng.normal(size=(N,12))+1j*rng.normal(size=(N,12));b=np.zeros_like(a)
 pairs=[(tuple((i+j)%n for i,j,n in zip(y,off,g.shape)),y,off) for y in C.ORIGINS for off in C.OFFSETS]
 origins=list(dict.fromkeys([x for x,y,off in pairs]+[y for x,y,off in pairs]));ori=np.array(origins);inphase=np.exp(-1j*mom@ori.T)/np.sqrt(N)
 # Charge-major inverse applied to native C^{-1} source columns.
 Zq=(Df@Tc@ci)[:,None,:,:]*inphase[:,:,None,None];Zq=Zq.transpose(0,2,1,3).reshape(N,12,-1)
 K1Z=np.zeros_like(Zq);herm_probe=0.;projector_tangent=0.
 for q in range(N):
  Hpq=Hcol(q);Mder=(pp[:,:,None]@Hpq@pm[q][None,None,:,:,:]+pm[:,:,None]@Hpq@pp[q][None,None,:,:,:])/(omega[:,:,None,None,None]+omega[q][None,None,:,None,None])
  hf=flatten(Hpq);pf=flatten(Mder)
  b+=hf@a[q]
  K1Z+=pf@Zq[q]
  # exact Sylvester and projector tangent check in spin/charge blocks for all p,q
  Pleft=pp[:,:,None];Pright=pp[q][None,None,:,:,:]
  projector_tangent=max(projector_tangent,float(np.max(abs(Pleft@Mder+Mder@Pright-Mder))))
  # derivative commutation [H0,K']= [K0,H']
  herm_probe=max(herm_probe,float(np.max(abs(H0[:,:,None]@Mder-Mder@H0[q][None,None,:,:,:]-(Pleft@Hpq-Hpq@Pright)))))
 araw=(Fp@a@T.T).reshape(g.n);br=(Fp@b@T.T).reshape(g.n);fourier_error=float(np.linalg.norm(Hp@araw-br)/np.linalg.norm(Hp@araw));assert fourier_error<1e-12
 assert projector_tangent<1e-12 and herm_probe<1e-12
 # P' = D^{-1} Γ K' D^{-1} Ci. Transform Fourier rows, convert to native spin-major.
 Pprime_native=np.einsum('xp,piR->xiR',Fp,T@Df@gf@K1Z,optimize=True).reshape(N,12,len(origins),12)
 Pflat_native=np.einsum('xp,piR->xiR',Fp,T@(-Zq+((Tc@ci)[None,:,None,:]*inphase[:,None,:,None]).reshape(N,12,-1)),optimize=True).reshape(N,12,len(origins),12)
 # use original exact common gauge transform for comparison with geodesic output
 Oo=np.array([np.kron(B.I4,o) for o in O]);ind={x:i for i,x in enumerate(origins)}
 def get(M,x,y,scramble=True):
  X=M[g.idx[x],:,ind[y],:]
  return Oo[g.idx[x]]@X@Oo[g.idx[y]].T if scramble else X
 # Independent baseline stored in unscrambled frame
 p0=json.loads(open('flat_protected_944872.jsonl').readline())['profiles'];allrows=[];flaterr=0.
 def arr(q):return np.asarray(q['real'])+1j*np.asarray(q['imag'])
 for (x,y,off),baseline in zip(pairs,p0):
  M=get(Pprime_native,x,y);mx=C.neutral_mean(get(Pprime_native,x,x));my=C.neutral_mean(get(Pprime_native,y,y));ff=F.cf(M,mx,my)
  flaterr=max(flaterr,float(np.max(abs(get(Pflat_native,x,y,False)-arr(baseline['protected']['centered_cross_block'])))))
  # F.cf(M', means') directly computes quadratic coefficient (flat w and local axial vanish).
  rr=F.cf(get(Pflat_native,x,y),C.neutral_mean(get(Pflat_native,x,x)),C.neutral_mean(get(Pflat_native,y,y)))
  assert np.max(abs(arr(rr['w'])))<1e-14 and np.max(abs(arr(rr['axial_singleton_x'])))<1e-14
  allrows.append(dict(x=x,y=y,offset=off,derivative=ff))
 assert flaterr<1e-12
 agg={k:sum(complex(arr(r['derivative'][k])) for r in allrows) for k in ('quadratic_pseudovector','det_discrepancy','Fcross','Ffull','axial_local_product')}
 Wprime=np.array([arr(r['derivative']['w']) for r in allrows]);compare=[]
 data=[json.loads(l) for l in open('geodesic_944872.jsonl') if l.strip()];data=[(r['s'],r['data']['profiles']) for r in data if r['event']=='point']+[(1.,json.loads(open('larger_944872.jsonl').readlines()[-1])['profiles'])]
 for s,ps in data:
  wp=np.array([arr(r['protected']['w']) for r in ps])/s
  compare.append(dict(s=s,w_over_s_vs_exact_derivative_rel=float(np.linalg.norm(wp-Wprime)/np.linalg.norm(Wprime)),quad_over_s2=float(sum(arr(r['protected']['quadratic_pseudovector']).real for r in ps)/s**2)))
 np.savez_compressed('frechet_geodesic_944872.npz',U0=U0,U1=U1,Uprime=Uprime,Rprime=Rprime,Q=Q,theta=th,Pprime=Pprime_native,Pflat=Pflat_native,origins=ori,shape=sh)
 print(json.dumps(dict(event='frechet',elapsed=time.monotonic()-t,input_sha=hashlib.sha256(Path(path).read_bytes()).hexdigest(),sparse_fd_error=sparse_fd,free_symbol_error=float(np.max(abs(check))),fourier_Hprime_error=fourier_error,projector_tangent_error=projector_tangent,differentiated_commutator_error=herm_probe,flat_reader_error=flaterr,aggregate={k:A.fmt(a) for k,a in agg.items()},compare=compare,profiles=allrows)),flush=True)
if __name__=='__main__':
 with threadpool_limits(limits=2):main()
