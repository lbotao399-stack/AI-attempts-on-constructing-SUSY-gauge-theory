from pathlib import Path
from hashlib import sha256
import numpy as np, mpmath as mp
from scipy.linalg.blas import zgemm
import json
# Reuse verified literal AP unscaled native Fourier symbols, not prior output.
src=Path('e07_kl_free_wide_link_complement.py').read_text()
exec(src[:src.index('H=np.concatenate')])
from wilson_gauge import curvature,adjoint
from ward_sample import BIVECTOR
md=lambda a,b:zgemm(1.,a,b)
orig=(0,0,0,0);e1=((0,1,0,0),2);e2=((2,1,0,0),2);e3=((3,1,0,0),2)
q=((5,0,0,0),0);x=((4,3,2,2),3)
cands=[(e1,e2),(e1,e3)]
ports=sorted({orig}|{tuple(X[i]) for ed in (e1,e2,e3,q,x) for i in (site(ed[0]),geo[1][site(ed[0]),ed[1]])})
rts=list(map(site,ports))
dofs=np.concatenate([np.arange(12*i,12*(i+1))for i in rts])
H=np.concatenate([np.einsum('xab,ij->xaibj',column(o),np.eye(3)).reshape(N0,12,12)for o in rts],axis=2).reshape(N0*12,-1)
Hf=H[dofs]
rhs=np.zeros_like(H);rhs[dofs,:]=np.eye(len(dofs))
II=np.zeros((N0,4,4));II[:,:,0]=1
walk,rot=shifts(II,geo)
err=4*H+hop(H.reshape(N0,4,3,-1),walk,rot).reshape(H.shape)-rhs
res=float(np.linalg.norm(err));assert res<1e-11
print('actual original native columns and residual',len(dofs),res,flush=True)
def defineU(z,c):
 a=np.zeros(4);a[0]=(1-z*z)/(1+z*z);a[c]=2*z/(1+z*z);return a
def mat_add(u,ed,A):
 pos,idx=ed; a=site(pos); b=int(geo[1][a,idx])
 r=adjoint(u)-np.eye(3)
 pa=12*rts.index(a);pb=12*rts.index(b)
 v=-1 if idx==0 and pos[0]==5 else +1
 A[pa:pa+12,pb:pb+12]+=-v*np.kron(PROJECTORS[2*idx],r)
 A[pb:pb+12,pa:pa+12]+=-v*np.kron(PROJECTORS[2*idx+1],r.T)

def true_source(U,G0):
 F0,_=curvature(U,geo); R=adjoint(U)
 B=np.einsum('pi,pab->iab',F0[site(orig),3:],BIVECTOR[3:]).transpose(1,0,2).reshape(12,4)
 left=np.zeros((4,4),dtype=complex)
 Cnorm=0.
 mats=np.einsum('pab,bc->pac',BIVECTOR,GAMMA[0])
 for t0,coef in ((2,-.5),(3,.5)):
  y=np.flatnonzero(X[:,0]==t0); z=geo[1][y,0]
  f0=np.einsum('xij,xpj->xpi',R[y,0],F0[z])-F0[y]
  A=np.einsum('xpi,pab->axbi',f0,mats)
  Cnorm+=np.sqrt(2)*np.linalg.norm(A)/2
  g0=np.einsum('xij,xbjk->xbik',R[y,0],G0[z])-G0[y]
  left+=coef*np.einsum('axbi,xbic->ac',A,g0)
 value=np.einsum('ab,ba->',GAMMA[0],left)
 assert abs(value.imag)<1e-12
 return float(value.real),float(np.linalg.norm(B)),Cnorm
# Literal first bare mass tangent inverse Fourier is -D0^-2.
aD= D0.copy()
D0=-np.einsum('pij,pjk->pik',aD,aD,optimize=False)
Ht=np.concatenate([np.einsum('xab,ij->xaibj',column(o),np.eye(3)).reshape(N0,12,12)for o in rts],axis=2).reshape(N0*12,-1)
Htf=Ht[dofs]
D0=aD
dert=4*Ht+hop(Ht.reshape(N0,4,3,-1),walk,rot).reshape(H.shape)+H
rt=float(np.linalg.norm(dert)); assert rt<1e-11
def S(U):
 F0,_=curvature(U,geo)
 return np.einsum('pi,pab->iab',F0[site(orig),3:],BIVECTOR[3:]).transpose(1,0,2).reshape(12,4)

# Native real Wilson x tilt exactly centered beta48: all attached
# other three links remain I. Positive Gauss rule of degree 5.
mp.mp.dps=75
w=lambda z:mp.sqrt(1-z*z)*mp.exp(48*(z-1))
mom=[mp.quad(lambda z:w(z)*z**j,[-1,0,1])for j in range(7)]
M=mp.matrix([[mom[i+j]for j in range(3)]for i in range(3)])
v=mp.lu_solve(M,mp.matrix([-mom[i+3]for i in range(3)]))
roots=mp.polyroots([1,v[2],v[1],v[0]],maxsteps=500)
V=mp.matrix([[r**j for r in roots]for j in range(3)])
weights=mp.lu_solve(V,mp.matrix([mom[j]/mom[0]for j in range(3)]))
assert all(0<k<1 for k in weights)
assert max(abs(sum(w*r**j for w,r in zip(weights,roots))-mom[j]/mom[0])for j in range(6))<mp.mpf('1e-65')
phi=(1+np.sqrt(5))/2
ang=np.array([(0,a,b*phi)for a in (-1,1) for b in (-1,1)]+[(b*phi,0,a)for a in (-1,1)for b in (-1,1)]+[(a,b*phi,0)for a in (-1,1)for b in (-1,1)])/np.sqrt(1+phi*phi)
results=[]
for labels in cands:
 for sgn in (-1,1):
  U=II.copy()
  even=[defineU(.0009,1),defineU(sgn*.0009,1)]
  qv=defineU(.00000025,3)
  Dbase=np.zeros_like(Hf)
  for yy,z in list(zip(labels,even))+[(q,qv)]:
   U[site(yy[0]),yy[1]]=z
   mat_add(z,yy,Dbase)
  broot=S(U);o=12*rts.index(0)
  Y0=np.zeros((len(dofs),4),dtype=complex);Y0[o:o+12]=broot
  vals=[]
  for a,w0 in zip(roots,weights):
   for v in ang:
    qx=np.r_[float(a),float(mp.sqrt(1-a*a))*v]
    D=Dbase.copy()
    mat_add(qx,x,D)
    U[site(x[0]),x[1]]=qx
    K=np.eye(len(dofs))+md(D,Hf)
    Y=np.linalg.solve(K,Y0)
    Hs=md(H,Y)
    Q,Rq=np.linalg.qr(K)
    pf=float(np.sqrt(np.prod(np.abs(np.diag(Rq)))))
    ea=float(np.linalg.norm(md(K,Y)-Y0));er=float(np.linalg.norm(md(Q,Rq)-K))
    g,BB,CC=true_source(U,Hs.reshape(N0,4,3,4))
    Ki=np.linalg.solve(K,np.eye(len(dofs)))
    Dr=md(D,Htf)
    Yt=-md(Ki,md(Dr,Y))
    Hst=md(Ht,Y)+md(H,Yt)
    gt,_,_=true_source(U,Hst.reshape(N0,4,3,4))
    ell=np.trace(md(Ki,Dr)).real/2
    GSn=float(np.linalg.norm(Hs))
    kin=float(np.linalg.norm(Ki,ord=2))
    Kres=float(np.linalg.norm(md(K,Ki)-np.eye(len(dofs))))
    vals.append([float(w0)/len(ang),pf,g,BB,CC,ea,er,gt,ell,GSn,kin,Kres,float(np.linalg.norm(Ki-np.eye(len(dofs)))),float(np.linalg.norm(md(Q.conj().T,Q)-np.eye(len(dofs))))])
  mN=sum(d[0]*d[1]*d[2]for d in vals)
  mD=sum(d[0]*d[1]for d in vals)
  mt=sum(d[0]*d[1]*(d[7]+d[8]*d[2])for d in vals)
  print('GENUINE full x direct raw conditioned chart',labels,sgn,mN,mD,mt,'true B0',vals[0][3],flush=True)
  results.append(dict(labels=labels,sgn=sgn,N=mN,D=mD,N_m=mt,vals=vals))
out=dict(scope='true complete spatial x at fixed exact nonflat other exterior and unscaled native AP m=0 up to free positive factor; direct deterministic estimates until directed confirmation',
  q=(q,2.5e-7),ports=[[int(z)for z in a]for a in ports],residual=res,mass_tangent_residual=rt,roots=list(map(str,roots)),weights=list(map(str,weights)),rows=results)
Path('e07_kl_wide_x_actual_signed_chart.json').write_text(json.dumps(out,indent=2))
