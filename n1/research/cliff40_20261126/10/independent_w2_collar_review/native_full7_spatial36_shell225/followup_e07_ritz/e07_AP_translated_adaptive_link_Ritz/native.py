from pathlib import Path
import contextlib,io,runpy,hashlib,json,time
import numpy as np
from scipy.linalg import eigvalsh
p=Path(__file__).resolve().parent.parent/'e07_AP_directional_link_pair_Ritz/native.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='84298e4ff11417d6eae42761d0fb464bfa84c6066aa27c2a9e4abf7cdd0bbecc'
out=io.StringIO()
with contextlib.redirect_stdout(out): d=runpy.run_path(str(p))
t0=time.monotonic()
g=d['g'];c=d['c']; Y=d['Y']; A=d['A']; d0=d['d0']; f=d['f'];Q=d['Q']; q=d['q']; mm=d['mm']
qf=d['Yq'];ns=216
rows=[]; cols=[];cs=[]; dirs=[]
for j in range(3):
 K=.5j*mm(g['eps'],g['sx'][j])
 for i,x in enumerate(c['ids']):
  y=c['local'][c['fw'][x,j+1]]
  R=np.kron(K,g['r'][x,j+1])
  C=-R.conj()/np.sqrt(1.5)
  assert abs(np.vdot(C,C).real-1)<1e-14
  rows.append(i);cols.append(y);cs.append(C);dirs.append(j)
xs=np.array(rows);ys=np.array(cols);C=np.array(cs);nn=len(xs)
assert nn==648
AA=A.reshape(ns,6,ns,6).transpose(0,2,1,3)
CC=Q.reshape(ns,6,ns,6).transpose(0,2,1,3)
alpha=np.einsum('mij,mij->m',CC[xs,ys].conj(),C,optimize=False)
h=f[:,None]*alpha[None,:]
E=np.arange(nn);sl=np.arange(6)
h[xs[None,:]*6+sl[:,None],E]-=np.einsum('mab,mb->ma',C,qf.reshape(ns,6)[ys],optimize=False).T
h[ys[None,:]*6+sl[:,None],E]+=np.einsum('mab,ma->mb',C,qf.reshape(ns,6)[xs],optimize=False).T
T=np.empty((nn,nn),complex)
def prod(A,B):return np.einsum('mij,mjk->mik',A,B,optimize=False)
for l,(x,y) in enumerate(zip(xs,ys)):
 a=prod(prod(AA[x,xs],C),AA[y,ys].transpose(0,2,1))
 b=prod(prod(AA[x,ys],C.transpose(0,2,1)),AA[y,xs].transpose(0,2,1))
 T[l]=d0*np.einsum('ij,mij->m',C[l].conj(),a-b,optimize=False)
Hy=mm(Y,h)
F=np.zeros((nn+1,nn+1),complex);F[0,0]=d0
F[0,1:]=mm(f.conj()[None,:],Hy);F[1:,0]=F[0,1:].conj()
F[1:,1:]=T+mm(h.conj().T,Hy)
assert np.max(abs(F-F.conj().T))<2e-10
E0=np.zeros((nn+1,4),complex);E0[0,0]=1
E0[E+1,np.array(dirs)+1]=1/np.sqrt(ns)
err=np.max(abs(mm(E0.conj().T,mm(F,E0))-d['F']))
assert err<1e-9
t=d['Dplus'];u=d['Dminus'];low=np.r_[t[0],np.repeat(t[1],nn)]; high=np.r_[u[0],np.repeat(u[1],nn)]
D=F/np.sqrt(np.outer(low,low)); DD=F/np.sqrt(np.outer(high,high))
e=eigvalsh(D,check_finite=False); ee=eigvalsh(DD,check_finite=False)
assert e[0]>0
m=D[0,0].real
row=json.loads(out.getvalue())
row.update({'translated_width':len(e),'no_outer_integral':True,'localized_genuine_F33_relative_min_max':(float(min(np.diag(F).real[1:])/d0),float(max(np.diag(F).real[1:])/d0)),'common_directional_crosscheck_abs':float(err),'translational_squeezed_alpha_norm_sq':float(np.vdot(alpha,alpha).real),'translated_gain_lower_metric':float(np.sum((e/m)**6)),'translated_gain_upper_metric':float(np.sum((ee/m)**6)),'translated_top2_lower_metric_relative_eigenvalues':(e[-2:]/m).tolist(),'extra_CPU_wall_s':time.monotonic()-t0})
print(json.dumps(row))

