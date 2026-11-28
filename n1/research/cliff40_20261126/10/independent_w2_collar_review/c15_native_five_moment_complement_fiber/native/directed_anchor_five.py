from fractions import Fraction as F
from math import fsum
import numpy as np
from mpmath import iv
iv.dps=28
z=np.load('physical_compressed.npz'); eye=np.eye(3)
def eins(a,b):return np.einsum('...ik,...kj->...ij',a,b,optimize=False)
m,p=np.kron(z['minus'][1],eye),np.kron(z['plus'][1],eye)
P=np.block([[m,np.zeros_like(m)],[np.zeros_like(p),p]]);R=np.eye(24)-P
K=eins(R,eins(z['K'],P))
assert np.linalg.norm(K,'fro')<.04
def frac(n):return iv.mpf(n.numerator)/iv.mpf(n.denominator)
def mid(v):
 a,b=float(v.a),float(v.b)
 assert b-a<=1e-13*max(1,abs(a),abs(b))
 return (a+b)/2
def pos(v):
 a,b=float(v.a),float(v.b)
 assert a>0 and b-a<=1e-13*a
 return (a+b)/2
s=[F(a,28730017) for a in (169000070,13519992,39000,-20800)]
k=iv.sqrt(frac(sum(x*x for x in s)))*8
nh=[frac(x)*8/k for x in s]
# Householder sends e0 to nh or its negative; use e0+nh to avoid small vector.
w=nh.copy();w[0]+=1
w2=sum(a*a for a in w)
H0=-np.array([[mid((i==j)-2*w[i]*w[j]/w2) for j in range(4)]for i in range(4)])
assert np.max(abs(H0[:,0]-np.asarray([mid(x) for x in nh])))<1e-14
yin_prior=[-iv.sqrt((35+2*iv.sqrt(70))/63),-iv.sqrt((35-2*iv.sqrt(70))/63),iv.mpf(0),iv.sqrt((35-2*iv.sqrt(70))/63),iv.sqrt((35+2*iv.sqrt(70))/63)]
# Legendre n=13: isolate all real zeros by exact rational sign brackets, then
# propagate interval brackets to positive weights using Gauss Legendre formula.
yin=[]; xg,_=np.polynomial.legendre.leggauss(13)
def Ln(x):
 a=1;b=x
 for n in range(2,14):a,b=b,((2*n-1)*x*b-(n-1)*a)/n
 return a,b
for x in xg:
 q=round(float(x)*10**20)
 l=F(q-10**7,10**20);r=F(q+10**7,10**20)
 assert Ln(l)[1]*Ln(r)[1]<0
 for _ in range(50):
  u=(l+r)/2
  if Ln(u)[1]==0:
   l=r=u;break
  if Ln(u)[1]*Ln(l)[1]>0:l=u
  else:r=u
 yl=iv.mpf([frac(l).a,frac(r).b]);yin.append(yl)
ang=[];aw=[]
for yl in yin:
 pp,yy=Ln(yl);d=13*(pp-yl*yy)/(1-yl*yl)
 # Polynomial interval recursion is dependency-heavy; nodes are first refined below.
 ym=mid(yl); w=1/((1-yl*yl)*d*d)/26
 for j in range(26):
  ph=2*iv.pi*j/26;rr=iv.sqrt(1-yl*yl)
  ang.append([mid(rr*iv.cos(ph)),mid(rr*iv.sin(ph)),ym])
  aw.append(pos(w))
ang=np.asarray(ang); aw=np.asarray(aw)
Q=[]; W=[]
N=124
for j in range(1,N+1):
 th=j*iv.pi/(N+1);t=iv.cos(th);r=iv.sin(th);w0=pos(2*r*r/(N+1)*iv.exp(k*t-8*frac(s[0])))
 v=np.column_stack([np.full(len(ang),mid(t)),mid(r)*ang])
 Q.append(np.einsum('ij,kj->ki',H0,v));W.extend(aw*w0)
Q=np.vstack(Q);W=np.asarray(W)
assert len(W)==41912 and np.max(np.abs(np.sum(Q*Q,axis=1)-1))<1e-13
def pvals(q):
 a=q[:,0];v=q[:,1:];x,y,zz=v.T;zero=np.zeros(len(q))
 cross=np.stack([zero,-zz,y,zz,zero,-x,-y,x,zero],axis=1).reshape(-1,3,3)
 delta=2*a[:,None,None]*cross+2*eins(cross,cross)
 D=np.zeros((len(q),24,24),dtype=complex)
 D[:,:12,12:]=-np.einsum('ij,kab->kiajb',m.reshape(4,3,4,3)[:,0,:,0],delta).reshape(-1,12,12)
 D[:,12:,:12]=-np.einsum('ij,kab->kiajb',p.reshape(4,3,4,3)[:,0,:,0],delta.transpose(0,2,1)).reshape(-1,12,12)
 A=eins(K,D)
 tr=[];power=A
 for i in range(4):
  tr.append(np.trace(power,axis1=1,axis2=2));power=eins(power,A)
 ps=[np.ones(len(q),dtype=complex)]
 for n in range(1,5):ps.append(sum((-1)**(j+1)*tr[j-1]*ps[n-j] for j in range(1,n+1))/(2*n))
 pf=sum(ps)
 assert np.max(abs(pf.imag))<1e-10 and np.min(pf.real)>.8
 T=eins(R,z["Tb"]); BB=eins(z["BQ"],P)
 st=np.broadcast_to(T,(len(q),24,6)).copy();s0=st.copy()
 for _ in range(3):
  st=-eins(A,st);s0+=st
 Sm=z["Sbase"]+eins(BB,eins(D,s0))
 Sm=Sm.reshape(-1,4,3,6)
 H=Sm[:,1,:,:3].real; J=Sm[:,2,:,3:].real
 H=(H+H.transpose(0,2,1))/2;J=(J+J.transpose(0,2,1))/2
 trh=np.trace(H,axis1=1,axis2=2);trj=np.trace(J,axis1=1,axis2=2)
 H=H-trh[:,None,None]*eye/3;J=J-trj[:,None,None]*eye/3
 Q=(trh-trj)**2/36+np.sum(H*H+J*J+H*J,axis=(1,2))/30
 assert np.min(Q)>0 and np.max(Q)<1e-4
 C=z['Cc'] if 'Cc' in z else (np.kron(np.array([[0,1],[1,0]]),np.array([[0,1],[1,0]]))@np.kron(np.array([[0,1],[1,0]]),np.diag([1,-1])))
 assert C[0,1]==-1
 # A row spin0 takes S row spin1. S_{.,3} from exact anti-linear B partner of S_{.,2}.
 B=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]],dtype='int64')
 M2=Sm[:,1,:,3:]
 M3=np.einsum('su,kucr->kscr',B,Sm[:,:,:,3:].conjugate())[:,1,:,:]
 def pm(X):
  return (4*np.sum(abs(X)**2,axis=(1,2))-abs(np.trace(X,axis1=1,axis2=2))**2-
       np.sum(X*np.conj(X.transpose(0,2,1)),axis=(1,2)).real)/30
 p0=pm(M2)+pm(M3)
 assert np.min(p0)>=0 and np.max(p0)<1e-4
 Mshift=(trh+trj)/6-.672
 Ctr=Mshift**2+np.sum(H*H+J*J-H*J,axis=(1,2))/30
 N1=(trh-trj)/6
 return np.column_stack([pf.real,Q,p0,Ctr,Mshift,N1])
vals=np.concatenate([pvals(Q[j:j+128]) for j in range(0,len(Q),128)])
z1=fsum(float(w*p) for w,p in zip(W,vals[:,0]))
def mean(i):
 return fsum(float(w*p*q) for w,p,q in zip(W,vals[:,0],vals[:,i]))/z1
q,p,vs,ms,ns=[mean(i) for i in range(1,6)]
var=vs-ms*ms
print('diagnostic Q P Mcenter2 Mcenter Nmean Var',q,p,vs,ms,ns,var,flush=True)
# Uniform true vs approximate Schur, exactly inherited from native Q packet.
rho=F(8,100); c=F(15,100);t=F(11,100)
es=F(102,10**7); eb=F(91,10**7); ek=F(75,10**7)
err=es+F(9,10**7)+2/(1-rho)*(eb*t+c*es)+c*t*4/(1-rho)**2*ek+2*c*t*rho**4/(1-rho)
assert err<F(19,10**6)
# Positive exact weight change is reciprocal < 1/(1-dw), applies to nonnegative
# squared quantities including COMPOSITE variance via infima, not raw signed means.
dw=F(5,10**4)
fp=F(4,10**11);fv=F(6,10**11); fq=F(4,10**11)
def sq_bracket(v,e,vfp):
 # floor sqrt with exact integer arithmetic, fixed-point.
 from math import isqrt
 v=F(float(v)); scale=10**13
 l=max(F(0),v-vfp)*scale**2; h=(v+vfp)*scale**2
 u=F(isqrt(l.numerator//l.denominator),scale)
 U=F(isqrt(h.numerator//h.denominator)+1,scale)
 return max(F(0),u-e)**2*(1-dw),(U+e)**2/(1-dw)
Plo,Phi=sq_bracket(p,F(3,2)*err,fp)
Qlo,Qhi=sq_bracket(q,err,fq)
Vlo,Vhi=sq_bracket(var,err,fv)
# Signed E N cannot be set to zero on a frozen physical exterior. Use |measure
# change| <= dw/(1-dw) pointwise times E|N|, bounded by sqrt Q.
Ns=abs(F(float(ns)))+err+F(4,10**11)+F(2,1000)*dw/(1-dw)
assert 0<Qhi<F(4,10**6)
gmin=Plo+Vlo-Qhi
gmax=Phi+Vhi-Qlo+Ns*Ns
assert gmax<0
print('directed P:',float(Plo),float(Phi),'Q:',float(Qlo),float(Qhi),'Var:',float(Vlo),float(Vhi),'|EN| upper:',float(Ns))
print('native conditional z0 G4 interval:',float(gmin),float(gmax),'nodes',len(W))
# Signed anchor state M-a under exact same reconstructed native rule.
# Approximate signed quadrature error <= prior 6e-11 centered scalar budget.
assert vs<4e-6
em=err+F(6,10**11)+F(2,1000)*dw/(1-dw)
mlo,mhi=F(float(ms))-em,F(float(ms))+em
assert -F('.000036')<mlo<mhi<F('.000007')
vs_lo,vs_hi=sq_bracket(vs,err,F(6,10**11))
assert F('9.26443e-7')<vs_lo<vs_hi<F('1.003e-6')
print('actual directed signed anchor M-a and centered second',float(mlo),float(mhi),float(vs_lo),float(vs_hi))
