from pathlib import Path
import numpy as np, hashlib, runpy, contextlib, io, json
from scipy.linalg import cho_solve,eigvalsh
from scipy.sparse import csr_matrix
from scipy.special import iv
p=Path(__file__).resolve().parent.parent/'e07_AP_actual_Ritz_metric/native.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='58ebb9e4556bec9a757f40dd090299ed71157e597e2ca5b7851bfafcdbf31adf'
buf=io.StringIO()
with contextlib.redirect_stdout(buf): z=runpy.run_path(str(p))
g=z['g']; c=g['d']; Q=g['Q']; mm=g['mm']; q=g['dim']
f=np.sqrt(486)*g['phis'].sum(axis=1)
Y=cho_solve(g['fac'],np.eye(q)); yf=mm(Y,f[:,None])[:,0];d0=np.vdot(f,yf).real;assert d0>0
A=Y-np.outer(yf,yf.conj())/d0
Yq=mm(Q.conj().T,f[:,None])[:,0]
haps=[]; PS=[]
for j in range(3):
 B=np.zeros((q,q),complex); K=.5j*mm(g['eps'],g['sx'][j])
 for i,x in enumerate(c['ids']):
  y=c['local'][c['fw'][x,j+1]]
  a=slice(6*i,6*i+6); b=slice(6*y,6*y+6)
  L=np.kron(K,g['r'][x,j+1]);B[a,b]+=L;B[b,a]-=L.T
 B=B.conj().T/18
 assert abs(.5*np.vdot(B,B).real-1)<1e-14 and np.max(abs(B+B.T))==0
 P=csr_matrix(B); PS.append(P)
 alpha=.5*np.vdot(Q,B)
 haps.append(alpha*f-P@Yq)
h=np.column_stack(haps); YM=mm(Y,h)
F=np.zeros((4,4),complex); F[0,0]=d0
F[0,1:]=mm(f.conj()[None,:],YM);F[1:,0]=F[0,1:].conj()
D0=np.zeros((3,3),complex)
for j,Pj in enumerate(PS):
 M=(Pj.T@A.T).T
 for i,Pi in enumerate(PS):
  rows,cols=Pi.nonzero(); data=np.asarray(Pi[rows,cols]).ravel()
  vals=np.array([np.sum(M[aa]*A[bb]) for aa,bb in zip(rows,cols)])
  D0[i,j]=d0*.5*np.vdot(data,vals)
D1=mm(h.conj().T,YM)
F[1:,1:]=D0+D1
assert np.max(abs(F-F.conj().T))<1e-10 and eigvalsh(F,check_finite=False)[0]>0
q1,q2,q3=[iv(n+1,8)/iv(1,8) for n in (1,2,3)]
eta=q1**4;kmin=q1**3*q3
Dplus=np.r_[486/eta,np.repeat(486/kmin,3)]
Dminus=np.r_[486/eta,np.repeat(481.5/eta,3)]
C=F/np.sqrt(np.outer(Dplus,Dplus));CC=F/np.sqrt(np.outer(Dminus,Dminus))
ee=eigvalsh(C,check_finite=False);eee=eigvalsh(CC,check_finite=False)
normal=C[0,0].real
row=json.loads(buf.getvalue())
row.update({'true_K_price_output_q2':q2,'true_input_min_K_bound':kmin,'native_normalized_F33_diag_vs_F11':(np.diag(F).real[1:]/d0).tolist(),'squeezed_share_diag':(np.diag(D1).real/np.diag(F[1:,1:]).real).tolist(),'native_max_F13_over_F11':float(np.max(abs(F[0,1:]))/d0),'lower_metric_Ritz_eigenvalues_over_g0':(ee/normal).tolist(),'pointwise_sixth_trace_gain_lower_metric':float(np.sum((ee/normal)**6)),'pointwise_sixth_trace_gain_upper_metric':float(np.sum((eee/normal)**6)),'true_metric_bracket_not_outer_volume':True})
print(json.dumps(row))

