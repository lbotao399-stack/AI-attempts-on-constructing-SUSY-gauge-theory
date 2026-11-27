from pathlib import Path
from hashlib import sha256
import sys,runpy,contextlib,io,time,itertools,json
import numpy as np
from scipy.linalg import cho_solve,solve,det
from numpy.polynomial.legendre import leggauss
base=Path(__file__).resolve().parent.parent
old=base/'e07_AP_actual_center_gaussian_gram/check.py'
assert sha256(old.read_bytes()).hexdigest()=='09701db8fdb62378e088251813b7ae948fe3f3d052e02dbc7d51179b2964d354'
sys.argv=[str(old),'7baed7503142b7dfd55cd11777357ad70e1354b21f41d0d8df6b6f77daac5f53']
with contextlib.redirect_stdout(io.StringIO()): d=runpy.run_path(str(old))
from ward_sample import BIVECTOR
from wilson_gauge import walk,PLANES
c=d['d']; Q=d['Q'];P=d['P'];M=d['M'];fac=d['fac'];mm=d['mm']; U=c['U'];ids=c['ids'];fw,bw=c['fw'],c['bw'];n=len(ids);dim=6*n
edges=[c['edges'][j] for j in (0,17)]
sites=[(c['local'][x],c['local'][fw[x,a]]) for x,a in edges];assert len(set(sum([list(k) for k in sites],[])))==4
idx=np.concatenate([np.arange(6*x,6*x+6) for pair in sites for x in pair])
r0=[d['r'][x,a] for x,a in edges]; V=U.copy()
def calc(q,r):
 for q0,(x,a) in zip((q,r),edges):V[x,a]=q0
 f=np.stack([sum(walk(V,fw,bw,ids,s[j:]+s[:j])[:,1:] for j in range(4))/2
 for a,b in PLANES[3:] for s in [[(a,1),(b,1),(a,-1),(b,-1)]]],axis=1)
 return np.einsum('xpa,ps->xsa',f,BIVECTOR[3:,0,:2].conj()).reshape(dim)/np.sqrt(486)
o=np.zeros(4);I=np.eye(4);p0=calc(o,o)
ph=np.column_stack([p0]+[calc(e,o)-p0 for e in I]+[calc(o,e)-p0 for e in I])
u1,u2=[U[x,a].copy() for x,a in edges]; xr=np.r_[1,u1,u2][:,None]
assert np.max(abs(mm(ph,xr)[:,0]-calc(u1,u2)))<1e-15
E=np.zeros((dim,24),complex);E[idx,np.arange(24)]=1
Y=cho_solve(fac,E); Z=cho_solve(fac,ph)
L=np.c_[Y,Q[:,idx]];R=np.c_[Q.conj().T[:,idx],-M[:,idx]+mm(M,mm(P,Q[:,idx]))]
G=np.r_[L[idx],R[idx]]
assert np.max(abs(G-G.conj().T))<1e-14
pp=[.5j*d['eps']@d['sx'][a-1] for x,a in edges]
C0=mm(R.conj().T,mm(Q.conj().T,L))
qL=.5*np.vdot(Q,Q).real; P0=mm(L.conj().T,ph)
zr=mm(Z,xr); qrzr=mm(Q,zr.conj()); s0=mm(R.conj().T,zr.conj())
# Reference v has no determinant correction yet and is normalized by the exact wedge norm.
nr=qL*np.vdot(zr,zr).real-np.vdot(qrzr,qrzr).real
nref=np.sqrt(nr); assert nr>0
zt=mm(zr.conj().T,Z); zl=mm(zr.conj().T,L)
QA=mm(Q,Z.conj()); QL=mm(Q,L.conj())
a0=mm(qrzr.conj().T,QA); a1=mm(qrzr.conj().T,QL)
b0=mm(L.conj().T,QA); b1=mm(L.conj().T,QL)
def delta(q,i):
 rd=c['adjoint'](q)-r0[i]
 s=np.zeros((12,12)); t=np.zeros((12,12),complex)
 s[:6,6:]=np.kron(np.eye(2),-.5*rd);s[6:,:6]=s[:6,6:].T
 t[:6,6:]=np.kron(pp[i],rd);t[6:,:6]=-t[:6,6:].T
 return s,t
def contract(x,ds):
 du=np.zeros((48,48),complex)
 for i,(bb,tt) in enumerate(ds):
  j=slice(i*12,(i+1)*12);k=slice(24+i*12,24+(i+1)*12)
  du[j,j]=bb;du[k,k]=-bb;du[j,k]=tt.conj().T;du[k,j]=tt
 b=np.eye(48)+mm(du,G)
 C=solve(b,du,check_finite=False)
 det0=det(b,check_finite=False); assert abs(det0.imag)<1e-10 and det0.real>0
 a=mm(C,mm(P0,x))
 pz=(mm(zt,x)-mm(zl,a))[0,0]
 pQ=qL-.5*np.einsum('ij,ji->',C,C0)
 # Linear mix <Q_ref bar(z_new), Q_new bar(z_ref)> factored through endpoint port.
 u=mm(C,s0)
 xy=(mm(a0,x.conj())-mm(a1,a.conj())).conj()[0,0]
 ly=mm(b0,x.conj())-mm(b1,a.conj())
 qz=xy-np.vdot(ly,u)
 return (pQ*pz-qz)*np.sqrt(det0.real)/nref
ref=contract(xr,[delta(u1,0),delta(u2,1)])
assert abs(ref-nref)<1e-12
def rule(k):
 from scipy.special import roots_chebyu
 u,w=roots_chebyu(k); w=w*(2/np.pi); z,r=leggauss(k);N=2*k
 deck=[]
 for i,j,h in itertools.product(range(k),range(k),range(N)):
  p=2*np.pi*h/N;f=np.sqrt(1-u[i]*u[i]);a=np.sqrt(1-z[j]*z[j])
  q=np.array([u[i],f*z[j],f*a*np.cos(p),f*a*np.sin(p)])
  # χ2 aligned to held raw reference quaternion; arbitrary left/right carries same n=2.
  deck.append((q,w[i]*r[j]/(2*N),delta(q,0),delta(q,1)))
 return deck
def calc_rule(k):
 D=rule(k); acc=np.zeros((2,2),complex)
 for q,w,ds,_ in D:
  a=np.array([1.,4*(np.dot(q,u1))**2-1])*w
  for r,t,_,es in D:
   b=np.array([1.,4*(np.dot(r,u2))**2-1])*t
   f=contract(np.r_[1,q,r][:,None],(ds,es))
   acc+=f*np.outer(a,b)
 return acc,len(D)**2
# Direct upper blocks on a genuinely simultaneous nonzero update.
from scipy.linalg import cho_factor
qq=np.array([.5,.5,-.5,.5]); rr=np.array([.5,-.5,.5,-.5])
bs=d['B'].copy();ps=P.copy()
for i,q in enumerate((qq,rr)):
 bd,p1=delta(q,i);j=idx[i*12:(i+1)*12]
 bs[np.ix_(j,j)]+=.25*bd; ps[np.ix_(j,j)]+=p1
fb=cho_factor(bs,lower=True); ms=.25*cho_solve(fb,np.eye(dim))
fa=cho_factor(4*bs+mm(ps.conj().T,mm(ms,ps)),lower=True)
qs=cho_solve(fa,mm(ps.conj().T,ms))
ar=np.r_[1,qq,rr][:,None]; zs=cho_solve(fa,mm(ph,ar))
logscale=np.log(np.real(np.diag(fb[0]))).sum()+np.log(np.real(np.diag(fa[0]))).sum()+dim*.5*np.log(.25)-d['f00log']
direct=(.5*np.vdot(Q,qs)*np.vdot(zr,zs)-np.vdot(mm(Q,zs.conj()),mm(qs,zr.conj())))*np.exp(logscale)/nref
err=abs(direct-contract(ar,[delta(qq,0),delta(rr,1)]));assert err<1e-11
del bs,ps,ms,fa,fb,qs
tic=time.monotonic(); A,nodes=calc_rule(4); AA,nodes2=calc_rule(5)
assert np.max(abs(A-AA))<2e-12
a=.5903752948221898
print(json.dumps({'two_link_deck_indices':[0,17],'sites':sites,'complex_mode_amplitudes_Q4_F00ref':[[[x.real,x.imag] for x in row] for row in A],'nodes':[nodes,nodes2],'q4_q5_max_diff':float(np.max(abs(A-AA))),'real_positive_mixed_projection_lower_component_F00ref_sq':float(abs(A[1,1])**2),'numeric_two_link_interaction_heat_increment_lower_F00ref_sq':float((1/a-1)**2*abs(A[1,1])**2),'independent_full_refactor_complex_abs':float(err),'factorized_scalar_mixed_projection_abs':float(abs(A[0,1]*A[1,0]/A[0,0])),'seconds':time.monotonic()-tic}))

