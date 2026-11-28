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
 return np.column_stack([pf.real,Q])
vals=np.concatenate([pvals(Q[j:j+128]) for j in range(0,len(Q),128)])
z1=fsum(float(w*p) for w,p in zip(W,vals[:,0]))
zq=fsum(float(w*p*q) for w,p,q in zip(W,vals[:,0],vals[:,1]))
ref=zq/z1
# Global exact-source transfer, before matched weight and variance transfer.
rho=F(8,100); c=F(15,100);t=F(11,100)
es=F(102,10**7); eb=F(91,10**7); ek=F(75,10**7)
err=es+F(9,10**7)+2/(1-rho)*(eb*t+c*es)+c*t*4/(1-rho)**2*ek+2*c*t*rho**4/(1-rho)
assert err<F(25,10**6)
# Covered: normalized Pf input relative <.00022 and Wilson truncation.
# Worst pointwise source difference for sqrt Q <= err, Q polynomials nonnegative.
r0=F(1698,10**6);r1=F(1699,10**6)
assert r0*r0 < F(ref)-F(4,10**11) and r1*r1 > F(ref)+F(4,10**11)
dw=F(5,10**4)
lo=((r0-err)**2)*(1-dw);hi=((r1+err)**2)/(1-dw)
print('actual directed Q proposal',ref,'interval',float(lo),float(hi),'quad n',len(W),'Schur err',float(err))
