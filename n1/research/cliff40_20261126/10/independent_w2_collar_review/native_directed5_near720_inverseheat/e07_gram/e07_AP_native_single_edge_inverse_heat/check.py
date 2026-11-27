import sys,runpy,hashlib,contextlib,io,itertools,json,time
from pathlib import Path
import numpy as np
from scipy.special import iv
from scipy.linalg.blas import zgemm
base=Path(__file__).resolve().parent.parent
op=base/'e07_AP_native_one_link_continuous_gram/check.py'
assert hashlib.sha256(op.read_bytes()).hexdigest()=='a8c9234548bb04a1cc14359f8c5c830f28938c3886d8534cfc2ec01b2977e2f0'
g={'__file__':str(op),'__name__':'__replay__'}
sys.argv=[str(op),'09701db8fdb62378e088251813b7ae948fe3f3d052e02dbc7d51179b2964d354']
s=op.read_text().replace('def port(q):','def port(q, full=False):').replace('return val*det.real','return (val*det.real,C,z[:,0],np.sqrt(det.real)) if full else val*det.real')
with contextlib.redirect_stdout(io.StringIO()):exec(compile(s,str(op),'exec'),g)
def mm(a,b):return zgemm(1,a,b)
def trace_dot(a,b):return np.einsum('...ij,...ji->...',a,b,optimize=False)
def gram(k):
 u0,w0 = g['radial'](k,0); n0,w1 = g['leggauss'](k);N=2*k-1
 vals=[]; C=[]; Z=[]; factor=[]; qs=[]; weights=[]
 for i,j,h in itertools.product(range(k),range(k),range(N)):
  u=u0[i];v=n0[j];a=2*np.pi*h/N;f=np.sqrt(1-u*u)
  q=np.dot(g['rot'],np.array([u,f*v,f*np.sqrt(1-v*v)*np.cos(a),f*np.sqrt(1-v*v)*np.sin(a)]))
  t,c,z,sc=g['port'](q,True);vals.append(t);C.append(c);Z.append(z);factor.append(sc)
  qs.append(q); weights.append(w0[i]*w1[j]/(2*N)*sc)
 C,Z,W=np.asarray(C),np.asarray(Z).T,np.asarray(weights)
 qs=np.asarray(qs);L,R,Q=g['L'],g['R'],g['Q'];LL,RR,C0=g['LL'],g['RR'],g['C0']
 S=mm(R.conj().T,Z.conj()); T=mm(Q,Z.conj())
 GZ=mm(Z.conj().T,Z); TT=mm(T.conj().T,T)
 LT=mm(L.conj().T,T)
 cr=trace_dot(C,C0[None])
 C_adj=np.transpose(C.conj(),(0,2,1))
 Rc=np.einsum('kij,jl->kil',C,RR,optimize=False)
 m=len(W); out=np.zeros(6); diag=[]; imag=[]
 for i in range(m):
  corr=trace_dot(mm(C_adj[i],LL)[None],Rc)
  qin=g['QL']-.5*(cr+cr[i].conj())+.5*corr
  # columns j of C_i S_j, C_j S_i respectively (both port width 24).
  F=mm(C[i],S); H=np.einsum('kij,j->ik',C,S[:,i],optimize=False)
  inn=TT[:,i]-np.sum(LT.conj()*H,axis=0)-np.sum(F.conj()*LT[:,i,None],axis=0)+np.sum(F.conj()*mm(LL,H),axis=0)
  row=(qin*GZ[i]-inn)*W[i]*W
  diag.append(abs(row[i]-vals[i]*(W[i]/factor[i])**2))
  x=np.einsum('ij,j->i',qs,qs[i],optimize=False)
  ch0=np.zeros(m);ch=np.ones(m)
  for n in range(6):
   out[n]+=(n+1)*np.sum(row.real*ch)
   ch0,ch=ch,2*x*ch-ch0
 assert max(diag)<1e-16
 return out
# Independent wedge convention, testing complex off-diagonal rather than only diagonal.
Ar=np.arange(25).reshape(5,5).astype(complex); Bi=(Ar.T+3)**2 + 1j*(Ar+1)**2
Ai=Ar**2+1j*(Ar+2).T
Ai=Ai-Ai.T; Bi=Bi-Bi.T
zi=np.array([1,3j,-2-1j,4,-2j]);zj=np.array([1j,7,-2j,4-2j,2])
def explicit(A,z):
 return np.array([A[i,j]*z[k]-A[i,k]*z[j]+A[j,k]*z[i] for i,j,k in itertools.combinations(range(5),3)])
identity=.5*np.vdot(Ai,Bi)*np.vdot(zi,zj)-np.vdot(mm(Ai,zj.conj()[:,None]),mm(Bi,zi.conj()[:,None]))
assert abs(np.vdot(explicit(Ai,zi),explicit(Bi,zj))-identity)<1e-7
tic=time.monotonic();p6=gram(6);p7=gram(7)
assert max(abs(p6-p7))<1e-12
hr=g['haar'][0]; wi=g['q6'][0]
assert abs(sum(p6)-hr)<1e-12 and min(p6)>-1e-12
q=iv(np.arange(1,7),8)/iv(1,8)
D=float(np.dot(p6,1/q))
print(json.dumps({'link_heat_projection_power_F00ref_sq_Q6':p6.tolist(),'projection_Q7':p7.tolist(),'Q6_Q7_max_diff':float(max(abs(p6-p7))),'thermal_link_heat_q0_to_q5':q.tolist(),'conditional_link_only_D_e_F00ref_sq':D,'conditional_D_e_over_Wilson_I':D/wi,'same_Haar_norm':hr,'same_Wilson_I':wi,'wall_seconds_post_port_setup':time.monotonic()-tic}))

