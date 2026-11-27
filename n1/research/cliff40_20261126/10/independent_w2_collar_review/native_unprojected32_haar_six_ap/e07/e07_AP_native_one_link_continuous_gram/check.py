import sys,runpy,contextlib,io,itertools,json,time,hashlib
from pathlib import Path
import numpy as np
from scipy.linalg import solve,eigh_tridiagonal
from numpy.polynomial.legendre import leggauss
import mpmath as mp
base=Path(__file__).resolve().parent.parent
old=base/'e07_AP_actual_center_gaussian_gram/check.py'
assert hashlib.sha256(old.read_bytes()).hexdigest()==sys.argv[1]
sys.argv=[str(old),'7baed7503142b7dfd55cd11777357ad70e1354b21f41d0d8df6b6f77daac5f53']
with contextlib.redirect_stdout(io.StringIO()): d=runpy.run_path(str(old))
c=d['d']; B=d['B']; M=d['M']; P=d['P']; fac=d['fac']; curv=d['curv']; Q=d['Q']; mm=d['mm']; U=c['U']; geo=c['geo']
from wilson_gauge import walk,PLANES,mul
from ward_sample import BIVECTOR
x,axis=c['edges'][0]; ids=c['ids'];fw=c['fw'];bw=c['bw'];n=len(ids);dim=6*n
y=fw[x,axis]; X=c['local'][x]*6; Y=c['local'][y]*6
idx=np.r_[np.arange(X,X+6),np.arange(Y,Y+6)]; r0=d['r'][x,axis]
# Four-period-native spatial plaquette leaves only; no temporal link in the scalar law.
V=U.copy()
def coeff(q):
 V[x,axis]=q
 f=np.stack([sum(walk(V,fw,bw,ids,s[j:]+s[:j])[:,1:] for j in range(4))/2
 for a,b in PLANES[3:] for s in [[(a,1),(b,1),(a,-1),(b,-1)]]],axis=1)
 w=8*sum(np.sum(walk(V,fw,bw,ids,[(a,1),(b,1),(a,-1),(b,-1)])[:,0]) for a,b in PLANES[3:])
 phi=np.einsum('xpa,ps->xsa',f,BIVECTOR[3:,0,:2].conj()).reshape(dim)/np.sqrt(486)
 return phi,w
phi0,w0=coeff(np.zeros(4))
vals=[coeff(q) for q in np.eye(4)]
phi=np.column_stack([phi0]+[a-phi0 for a,b in vals])
st=np.array([b-w0 for a,b in vals]); t=np.linalg.norm(st); assert 0<t<=32+1e-10
pcheck,wcheck=coeff(U[x,axis]); xx=np.r_[1,U[x,axis]]
assert np.max(abs(mm(phi,xx[:,None])[:,0]-pcheck))<1e-14 and abs(w0+st@xx[1:]-wcheck)<1e-12
from scipy.linalg import cho_solve
# Blocks of H^-1, only endpoint columns needed.
zero=np.zeros((dim,len(idx)),complex);zero[idx,np.arange(len(idx))]=1
YZ=cho_solve(fac,zero); Z=cho_solve(fac,phi)
L=np.c_[YZ,Q[:,idx]]
R=np.c_[Q.conj().T[:,idx],-M[:,idx]+mm(M,mm(P,Q[:,idx]))]
G=np.r_[L[idx],R[idx]]
assert np.max(abs(G-G.conj().T))<1e-14
LL=mm(L.conj().T,L);RR=mm(R.conj().T,R)
C0=mm(R.conj().T,mm(Q.conj().T,L))
QL=.5*np.vdot(Q,Q).real
P0=mm(L.conj().T,phi)
pp=.5j*(d['eps']@d['sx'][axis-1])
def port(q):
 rd=c['adjoint'](q)-r0
 B0=np.zeros((12,12));B0[:6,6:]=np.kron(np.eye(2),-.5*rd);B0[6:,:6]=B0[:6,6:].T
 T0=np.zeros((12,12),complex);T0[:6,6:]=np.kron(pp,rd);T0[6:,:6]=-T0[:6,6:].T
 delta=np.block([[B0,T0.conj().T],[T0,-B0]])
 M0=np.eye(24)+mm(delta,G)
 C=solve(M0,delta,assume_a='gen',check_finite=False)
 det=np.linalg.det(M0)
 assert abs(det.imag)<1e-10 and det.real>0
 a=np.r_[1,q][:,None]
 z=mm(Z,a)-mm(L,mm(C,mm(P0,a)))
 dQnorm=QL-np.trace(mm(C,C0)).real+.5*np.trace(mm(mm(C.conj().T,mm(LL,C)),RR)).real
 qz=mm(Q,z.conj())-mm(L,mm(C,mm(R.conj().T,z.conj())))
 val=dQnorm*np.vdot(z,z).real-np.vdot(qz,qz).real
 assert val>0
 return val*det.real
ref=port(U[x,axis]);norm=d['plain'] # plain center average, not baseline v(plus)
expected=d['norms'](d['V'].sum(axis=1))[0]
assert abs(ref-expected)<1e-12
# Weighted 6x6 Jacobi, high-precision source moments; double accumulation of actual geometry.
mp.mp.dps=50
def radial(k, t0):
 tm=mp.mpf(float(t0))
 moments=[mp.quad(lambda x:mp.exp(tm*x)*mp.sqrt(1-x*x)*x**j,[-1,0,1]) for j in range(2*k)]
 moments=[x/moments[0] for x in moments]
 def dot(x,y,d=0):return sum(a*b*moments[i+j+d] for i,a in enumerate(x) for j,b in enumerate(y))
 vectors=[];alpha=[];beta=[]
 for j in range(k):
  v=[mp.mpf(0)]*j+[mp.mpf(1)]
  for p in vectors:
   h=dot(v,p)
   for i,a in enumerate(p):v[i]-=h*a
  v=[a/mp.sqrt(dot(v,v)) for a in v]
  alpha.append(float(dot(v,v,1)))
  if j:beta.append(float(dot(v,vectors[-1],1)))
  vectors.append(v)
 ev,es=eigh_tridiagonal(alpha,beta)
 w=es[0]**2
 assert max(abs(sum(w*ev**j)-float(m)) for j,m in enumerate(moments))<5e-14
 return ev,w
rot=np.column_stack([mul(st/t,e) for e in np.eye(4)])
assert np.max(abs(rot.T@rot-np.eye(4)))<1e-14
def integrate(k,t0):
 z0,w0=radial(k,t0); z1,w1=leggauss(k);N=2*k-1
 s=0.;low=np.inf;high=0.
 for i,j,h in itertools.product(range(k),range(k),range(N)):
  u=z0[i];v=z1[j];a=2*np.pi*h/N;f=np.sqrt(1-u*u)
  q=np.dot(rot,np.array([u,f*v,f*np.sqrt(1-v*v)*np.cos(a),f*np.sqrt(1-v*v)*np.sin(a)]))
  a=port(q);low=min(low,a);high=max(high,a);s+=a*w0[i]*w1[j]/(2*N)
 return [s,low,high,k*k*N]
# Independently rebuild whole A_s at one nonzero update; not just two quadratures of same port.
from scipy.linalg import cho_factor
qq=mul(st/t,np.array([.5,.5,-.5,.5]))
rr=c['adjoint'](qq)-r0
N=B.copy(); N[X:X+6,Y:Y+6]+=np.kron(np.eye(2),-rr/8); N[Y:Y+6,X:X+6]+=np.kron(np.eye(2),-rr.T/8)
NN=P.copy();sub=np.kron(pp,rr)
NN[X:X+6,Y:Y+6]+=sub; NN[Y:Y+6,X:X+6]-=sub.T
nf=cho_factor(N,lower=True); Mn=.25*cho_solve(nf,np.eye(dim))
An=4*N+mm(NN.conj().T,mm(Mn,NN)); af=cho_factor(An,lower=True)
Qn=cho_solve(af,mm(NN.conj().T,Mn))
zn=cho_solve(af,mm(phi,np.r_[1,qq][:,None]))
ln=2*np.log(np.real(np.diag(nf[0]))).sum()+2*np.log(np.real(np.diag(af[0]))).sum()+dim*np.log(.25)
direct=(.5*np.vdot(Qn,Qn).real*np.vdot(zn,zn).real-np.vdot(mm(Qn,zn.conj()),mm(Qn,zn.conj())).real)*np.exp(ln-2*d['f00log'])
err=abs(direct-port(qq)); assert err<1e-11
del N,NN,nf,Mn,An,af,Qn
tic=time.monotonic(); q6=integrate(6,t); q7=integrate(7,t); haar=integrate(6,0)
assert abs(q6[0]-q7[0])<1e-10
print(json.dumps({'true_native_Wilson_staple_t':t,'actual_sampled_zero':False,'one_raw_continuous_link_fixed_full_exterior':True,'cond_norm_plain_full_deck_over_F00ref_squared':ref,'wilson_conditional_mean_over_F00ref_squared_Q6':q6,'independent_Q7':q7,'nonzero_update_vs_full_refactor_abs':float(err),'haar_conditional_mean_over_F00ref_squared_Q6':haar,'wilson_to_haar_conditional_ratio':q6[0]/haar[0],'abs_difference':abs(q6[0]-q7[0]),'quadratures_wall_seconds':time.monotonic()-tic,'full_exterior_integrated':False}))

