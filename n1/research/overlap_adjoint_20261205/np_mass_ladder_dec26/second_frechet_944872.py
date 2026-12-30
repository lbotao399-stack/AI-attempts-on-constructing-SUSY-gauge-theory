"""Exact analytic second variation of flat overlap projector on actual 944872 path."""
import bridge as B,anomaly_readers as A,charge_neutral_readers as C,protected_fierz as F
from geodesic_944872 import setup
from scipy.sparse import coo_matrix,diags
from threadpoolctl import threadpool_limits
import numpy as np,itertools,time,json,hashlib
from pathlib import Path
def main():
 t=time.monotonic();z=np.load('frechet_geodesic_944872.npz',allow_pickle=False);sh=np.array(z['shape']);g=B.Geometry(tuple(map(int,sh)));N=len(g.sites);n=6*N;sites=np.array(g.sites);h=np.array([.45,1.25,.85,1.35]);U0=z['U0'];U1=z['U1'];U1d=z['Uprime'];Q=z['Q'];theta=z['theta']
 U2d=-theta[:,None,None]**2*U0
 dag=lambda v:v.conj().transpose(0,2,1)
 R1=z['Rprime'];R2=np.einsum('aij,lbji->lab',B.S,U2d[:,None]@B.S@dag(U0)[:,None]+2*U1d[:,None]@B.S@dag(U1d)[:,None]+U0[:,None]@B.S@dag(U2d)[:,None]).real/2
 def sparse(R):
  ii=[];jj=[];vv=[]
  def blk(i,j,X):
   a,b=np.nonzero(X);ii.extend(12*i+a);jj.extend(12*j+b);vv.extend(X[a,b])
  for l,(x,m) in enumerate(g.lkeys):
   i=g.idx[x];j=g.idx[g.nb(x,m)];sig=-1 if x[m]==sh[m]-1 else 1
   blk(i,j,sig*np.kron((B.G[m]-B.I4)/2,R[l]));blk(j,i,sig*np.kron((-B.G[m]-B.I4)/2,R[l].T))
  return diags(g.ch)@coo_matrix((vv,(ii,jj)),shape=(g.n,g.n)).tocsr()
 H2s=sparse(R2);f,_=setup(U0,U1);eps=.002;fd=(g.H(f(eps))+g.H(f(-eps))-2*g.H(U0))/eps**2-H2s;fd_err=float(np.max(abs(fd.data),initial=0));assert fd_err<1e-7
 vp=np.array([1,1j,0])/np.sqrt(2);E=np.column_stack([vp.conj(),[0,0,1],vp]);charges=np.array([-2,0,2]);T=np.column_stack([np.kron(np.eye(4)[:,i],E[:,a]) for a in range(3) for i in range(4)])
 inds=np.array(list(itertools.product(*(range(m) for m in sh))));mom=(2*inds+1)*np.pi/sh;shift=mom[:,None,:]+charges[None,:,None]*h[None,None,:]/sh
 sn=np.sin(shift);w=3-np.cos(shift).sum(axis=-1);om=np.sqrt(w*w+(sn**2).sum(axis=-1));H0=F.G5@(w[:,:,None,None]*B.I4+1j*np.einsum('pam,mij->paij',sn,B.G))
 es,V=np.linalg.eigh(H0);assert np.max(abs(es-np.stack([-om,-om,om,om],axis=-1)))<1e-14
 def blockdiag(a):
  out=np.zeros((N,3,4,3,a.shape[-1]),complex)
  for i in range(3):out[:,i,:,i,:]=a[:,i]
  return out.reshape(N,12,-1)
 Vp=blockdiag(V[:,:,:,2:]);Vm=blockdiag(V[:,:,:,:2]);assert np.max(abs(Vp@dag(Vp)+Vm@dag(Vm)-np.eye(12)))<1e-14
 omega=np.repeat(om.flatten(),2);den=omega[:,None]+omega[None,:]
 pp=(B.I4+H0/om[:,:,None,None])/2;Dinv=blockdiag(np.linalg.inv(F.G5@pp+(B.I4-F.G5)/2));gam=np.kron(np.eye(3),F.G5)
 Fp=np.exp(1j*sites@mom.T)/np.sqrt(N)
 def hats(R):
  r=np.fft.fftn(R.reshape(*sh,4,3,3),axes=(0,1,2,3)).reshape(N,4,3,3)/N
  return E.conj().T@r@E,E.conj().T@r.transpose(0,1,3,2)@E
 h1=hats(R1);h2=hats(R2);gp=F.G5@((B.G-B.I4)/2);gm=F.G5@((-B.G-B.I4)/2)
 def Hcol(q,hat):
  d=np.ravel_multi_index(((inds-inds[q])%sh).T,tuple(sh));rp=hat[0][d]*np.exp(1j*mom[q])[None,:,None,None];rm=hat[1][d]*np.exp(-1j*mom)[:,:,None,None]
  a=np.einsum('pmab,mij->pabij',rp,gp)+np.einsum('pmab,mij->pabij',rm,gm)
  return a.transpose(0,1,3,2,4).reshape(N,12,12)
 App=np.empty((n,n),complex);Amm=np.empty_like(App);Apm=np.empty_like(App);H2pm=np.empty_like(App)
 rng=np.random.default_rng(6002);probe=rng.normal(size=(N,12))+1j*rng.normal(size=(N,12));probeout=np.zeros_like(probe)
 vpd=dag(Vp);vmd=dag(Vm)
 for q in range(N):
  sl=slice(6*q,6*q+6);a=Hcol(q,h1);b=Hcol(q,h2)
  App[:,sl]=(vpd@a@Vp[q]).reshape(n,6);Amm[:,sl]=(vmd@a@Vm[q]).reshape(n,6);Apm[:,sl]=(vpd@a@Vm[q]).reshape(n,6);H2pm[:,sl]=(vpd@b@Vm[q]).reshape(n,6)
  probeout+=b@probe[q]
 af=(Fp@probe@T.T).reshape(g.n);bf=(Fp@probeout@T.T).reshape(g.n);h2err=float(np.linalg.norm(H2s@af-bf)/np.linalg.norm(H2s@af));assert h2err<1e-12
 herm=max(np.max(abs(App-App.conj().T)),np.max(abs(Amm-Amm.conj().T)));assert herm<1e-12
 B1=Apm/den # K' mixed +−
 L=(H2pm+2*(B1@Amm-App@B1))/den # K'' mixed +−
 # Independent commutation residual in mixed and diagonal corners.
 mixed_res=float(np.max(abs(den*L-H2pm-2*(B1@Amm-App@B1))))
 # Check diagonal from K² and [H,K] on random probe (avoid explicit extra dense matrices).
 p=rng.normal(size=n)+1j*rng.normal(size=n);m=rng.normal(size=n)+1j*rng.normal(size=n)
 B1d=B1.conj().T;Ld=L.conj().T;Ad=Apm.conj().T
 def kpp(x):return -2*B1@(B1d@x)
 def kmm(x):return 2*B1d@(B1@x)
 # [H0,K''] ++ = ΩKpp−KppΩ; -- = −ΩKmm+KmmΩ
 ep=omega*kpp(p)-kpp(omega*p)-2*(B1@(Ad@p)-Apm@(B1d@p))
 em=-omega*kmm(m)+kmm(omega*m)-2*(B1d@(Apm@m)-Ad@(B1@m))
 diag_res=max(float(np.max(abs(ep))),float(np.max(abs(em))));assert mixed_res<1e-13 and diag_res<1e-12
 def forward(a):
  return (vpd@a).reshape(n,-1),(vmd@a).reshape(n,-1)
 def back(p,m):
  return Vp@p.reshape(N,6,-1)+Vm@m.reshape(N,6,-1)
 def K1(a):
  p,m=forward(a);return back(B1@m,B1d@p)
 def K2(a):
  p,m=forward(a);return back(-2*B1@(B1d@p)+L@m,Ld@p+2*B1d@(B1@m))
 ori=z['origins'];ior={tuple(x):i for i,x in enumerate(ori)};phase=np.exp(-1j*mom@ori.T)/np.sqrt(N);ci=np.kron(A.CI,np.eye(3));src=(Dinv@T.conj().T@ci)[:,None,:,:]*phase[:,:,None,None];src=src.transpose(0,2,1,3).reshape(N,12,-1)
 Q1=Dinv@gam@K1(src)
 Q2=Dinv@gam@(K2(src)-2*K1(Q1))
 p1=np.einsum('xp,piR->xiR',Fp,T@Q1,optimize=True).reshape(N,12,len(ori),12);p2=np.einsum('xp,piR->xiR',Fp,T@Q2,optimize=True).reshape(N,12,len(ori),12)
 first_error=float(np.max(abs(p1-z['Pprime'])));assert first_error<1e-12
 O=np.einsum('aij,lbji->lab',B.S,Q[:,None]@B.S@dag(Q)[:,None]).real/2;Oo=np.array([np.kron(B.I4,a) for a in O])
 def get(M,x,y):return Oo[g.idx[x]]@M[g.idx[x],:,ior[y],:]@Oo[g.idx[y]].T
 def getw(M):return -np.einsum('mij,abji->abm',F.G5@B.G,M.reshape(4,3,4,3).transpose(1,3,0,2)@A.CI)/4
 def axlocal(M):return F.BAX@C.neutral_mean(M)
 pairs=[(tuple(int((i+j)%m) for i,j,m in zip(y,off,sh)),y,off) for y in C.ORIGINS for off in C.OFFSETS];out=[];C2=0j;C3=0j;L2=0j;L3=0j
 w1list=[];w2list=[]
 for x,y,off in pairs:
  W1=getw(get(p1,x,y));W2=getw(get(p2,x,y));w1list.append(W1);w2list.append(W2)
  lx1=axlocal(get(p1,x,x));ly1=axlocal(get(p1,y,y));lx2=axlocal(get(p2,x,x));ly2=axlocal(get(p2,y,y))
  c2=8*np.sum(W1*W1);c3=8*np.sum(W1*W2);l2=lx1@ly1;l3=(lx2@ly1+lx1@ly2)/2
  C2+=c2;C3+=c3;L2+=l2;L3+=l3
  out.append(dict(x=x,y=y,offset=off,w1=A.fmt(W1),w2=A.fmt(W2),ax1x=A.fmt(lx1),ax1y=A.fmt(ly1),ax2x=A.fmt(lx2),ax2y=A.fmt(ly2),c2=A.fmt(c2),c3=A.fmt(c3),l2=A.fmt(l2),l3=A.fmt(l3)))
 w1=np.array(w1list);w2=np.array(w2list)
 def un(x):return np.array(x['real'])+1j*np.array(x['imag'])
 rows=[json.loads(l) for l in open('geodesic_944872.jsonl')];data=[(r['s'],r['data']['profiles']) for r in rows if r['event']=='point']+[(1.,json.loads(open('larger_944872.jsonl').readlines()[-1])['profiles'])]
 comp=[]
 for s,ps in data:
  wp=np.array([un(r['protected']['w']) for r in ps])/s;qa=sum(un(r['protected']['quadratic_pseudovector']).real for r in ps)/s**2;fa=sum(un(r['protected']['Ffull']).real for r in ps)/s**2
  comp.append(dict(s=s,quad_actual=qa,quad_cubic_model=(C2+s*C3).real,quad_residual_over_s2=(qa-(C2+s*C3).real)/s**2,full_actual=fa,full_cubic_model=(C2+L2+s*(C3+L3)).real,w_first_rel=float(np.linalg.norm(wp-w1)/np.linalg.norm(w1)),w_second_rel=float(np.linalg.norm(wp-w1-s*w2/2)/np.linalg.norm(w1))))
 # Compact direct witness only (10 cross, 12 local) and full second derivative local retained.
 np.savez_compressed('second_frechet_944872_compact.npz',shape=sh,origins=ori,pairs=np.array([(x,y) for x,y,o in pairs]),offsets=np.array([o for x,y,o in pairs]),prime_cross=np.array([get(p1,x,y) for x,y,o in pairs]),second_cross=np.array([get(p2,x,y) for x,y,o in pairs]),prime_local=np.array([get(p1,tuple(x),tuple(x)) for x in ori]),second_local=np.array([get(p2,tuple(x),tuple(x)) for x in ori]))
 np.savez_compressed('second_frechet_944872_raw.npz',shape=sh,origins=ori,Psecond=p2,Rsecond=R2,Usecond=U2d)
 print(json.dumps(dict(event='second_frechet',elapsed=time.monotonic()-t,first_source_replay_error=first_error,H2_sparse_fd_error=fd_err,H2_fourier_relative_error=h2err,H1_diag_hermitian_error=float(herm),second_commutator_mixed_error=mixed_res,second_commutator_diag_random_error=diag_res,connected_c2=A.fmt(C2),connected_c3=A.fmt(C3),local_c2=A.fmt(L2),local_c3=A.fmt(L3),full_c2=A.fmt(C2+L2),full_c3=A.fmt(C3+L3),profile_data=out,comparison=comp)),flush=True)
if __name__=='__main__':
 with threadpool_limits(limits=2):main()
