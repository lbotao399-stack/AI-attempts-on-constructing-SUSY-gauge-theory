import sys,runpy,hashlib,contextlib,io,json
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor,cho_solve
from scipy.linalg.blas import zgemm
def mm(a,b):return zgemm(1,a,b)
base=Path(__file__).resolve().parent.parent
wp=base/'legacy/ward_sample.py'
assert hashlib.sha256(wp.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
prev=base/'e07_AP_actual_clover_center_sectors/check.py'
assert hashlib.sha256(prev.read_bytes()).hexdigest()==sys.argv[1]
sys.argv=[str(prev),str(base/'legacy/wilson_gauge.py')]
with contextlib.redirect_stdout(io.StringIO()): d=runpy.run_path(str(prev))
from ward_sample import BIVECTOR
U=d['U']; ids=d['ids']; fw=d['fw']; curv=d['A']; b=d['B']; local=d['local'];adj=d['adjoint']
r=adj(U); n=len(ids); dim=6*n
sx=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
eps=np.array([[0,1],[-1,0]],complex)
Bc=np.eye(3*n)
P=np.zeros((dim,dim),np.complex128)
for i,x in enumerate(ids):
 for j in range(3):
  y=local[fw[x,j+1]]
  xx=slice(3*i,3*i+3);yy=slice(3*y,3*y+3)
  ix=slice(6*i,6*i+6);iy=slice(6*y,6*y+6)
  Rij=r[x,j+1]
  Bc[xx,yy]-=Rij/8; Bc[yy,xx]-=Rij.T/8
  K=.5j*(eps@sx[j]);assert np.array_equal(K,K.T)
  P[ix,iy]+=np.kron(K,Rij); P[iy,ix]-=np.kron(K,Rij.T)
assert np.array_equal(P,-P.T) and abs(np.vdot(P,P).real-1944)<1e-8
Mc=.25*cho_solve(cho_factor(Bc,lower=True),np.eye(3*n))
assert np.max(abs(Mc-Mc.T))<2e-15
# expand color/site B, M to (site, upper spin, adjoint color)
def expand(X):return np.einsum('xyab,st->xsaytb',X.reshape(n,3,n,3).transpose(0,2,1,3),np.eye(2)).reshape(dim,dim)
B=expand(Bc)
M=expand(Mc)
As=4*B+mm(P.conj().T,mm(M,P))
bs=mm(P.conj().T,M)
fac=cho_factor(As,lower=True)
Q=cho_solve(fac,bs)
assert np.max(abs(Q+Q.T))<2e-15
phis=np.einsum('kxpa,ps->kxsa',curv,BIVECTOR[3:,0,:2].conj()).reshape(len(curv),dim).T/np.sqrt(486)
V=cho_solve(fac,phis)
R=np.max(abs(mm(As,V)-phis)); assert R<1e-13
ql=.5*np.vdot(Q,Q).real
def norms(Z):
 return ql*np.sum(abs(Z)**2,axis=0)-np.sum(abs(mm(Q,Z.conj()))**2,axis=0)
n_sq=norms(V)
assert min(n_sq)>0.
mu=np.tanh(b)
s2=(1/np.cosh(b))**2
mean=norms(V[:,0]+mm(V[:,1:],mu[:,None])[:,0])[0]
var=float(np.dot(s2,n_sq[1:]))
plain=float(n_sq.sum())
# native single orbital independent 4-sign enumeration and full covariance formula
choose=np.array([0,17,47,88])
fixed=V[:,0]+V[:,1:].sum(axis=1)-V[:,1+choose].sum(axis=1)
W=V[:,1+choose]
signs=np.array(list(__import__('itertools').product((-1,1),repeat=4))).T
a=b[choose]@signs; w=np.exp(a-max(a))
enum=np.dot(w,norms(fixed[:,None]+mm(W,signs)))/w.sum()
ans=norms(fixed+mm(W,mu[choose,None])[:,0])[0]+np.dot(s2[choose],norms(W))
assert abs(enum-ans)<1e-9
blog=4*np.log(np.diag(cho_factor(Bc,lower=True)[0])).sum()
alog=2*np.log(np.real(np.diag(fac[0]))).sum()
# det M=a^qdim / det B; log F00 = .5(log det B+qdim log a+log det As)
f00log=.5*(blog+dim*np.log(.25)+alog)
print(json.dumps({'native_N_slice_modes':dim,'freeze_all_108_projective_links_and_full_exterior':True,'native_phi_sector_count':len(curv),'F00_natural_log_numeric':float(f00log),'one_gaussian_factor_max_rhs_residual':float(R),'paired_skew_residual':float(np.max(abs(Q+Q.T))),'numeric_Wilson_center_mean_over_F00_sq':float(mean),'numeric_Wilson_center_variance_over_F00_sq':float(var),'numeric_Wilson_center_expected_norm_sq_over_F00_sq':float(mean+var),'numeric_Haar_center_expected_norm_sq_over_F00_sq':plain,'conditional_vs_uniform_center_ratio':float((mean+var)/plain),'explicit_4_edge_native_v_norm_sq_check_abs':float(abs(enum-ans)),'full_projective_spatial_integral_evaluated':False}))

