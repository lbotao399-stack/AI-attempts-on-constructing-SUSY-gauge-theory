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
yin=[-iv.sqrt((35+2*iv.sqrt(70))/63),-iv.sqrt((35-2*iv.sqrt(70))/63),iv.mpf(0),iv.sqrt((35-2*iv.sqrt(70))/63),iv.sqrt((35+2*iv.sqrt(70))/63)]
ang=[];aw=[]
for y in yin:
 # P5'(y)=(315y^4−210y^2+15)/8; probability weights, az=10.
 d=(315*y**4-210*y*y+15)/8
 ww=1/((1-y*y)*d*d)/10
 for j in range(10):
  ph=2*iv.pi*j/10
  rr=iv.sqrt(1-y*y)
  ang.append([mid(rr*iv.cos(ph)),mid(rr*iv.sin(ph)),mid(y)])
  aw.append(pos(ww))
ang=np.asarray(ang); aw=np.asarray(aw)
Q=[]; W=[]
N=116
for j in range(1,N+1):
 th=j*iv.pi/(N+1);t=iv.cos(th);r=iv.sin(th);w0=pos(2*r*r/(N+1)*iv.exp(k*t-8*frac(s[0])))
 v=np.column_stack([np.full(len(ang),mid(t)),mid(r)*ang])
 Q.append(np.einsum('ij,kj->ki',H0,v));W.extend(aw*w0)
Q=np.vstack(Q);W=np.asarray(W)
assert len(W)==5800 and np.max(np.abs(np.sum(Q*Q,axis=1)-1))<1e-13
def pvals(q):
 a=q[:,0];v=q[:,1:];x,y,z=v.T;zero=np.zeros(len(q))
 cross=np.stack([zero,-z,y,z,zero,-x,-y,x,zero],axis=1).reshape(-1,3,3)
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
 return pf.real
vals=np.concatenate([pvals(Q[j:j+128]) for j in range(0,len(Q),128)])
Z0=fsum(float(w) for w in W); Z1=fsum(float(w*v) for w,v in zip(W,vals))
ratio=Z1/Z0
eps=F(75,10**7); beta=F(81,1000)
pz=[F(1)]; dl=[F(0)]
for i in range(1,5):
 pz.append(sum(6*beta**j*pz[i-j] for j in range(1,i+1))/i)
 dl.append(sum(6*beta**j*dl[i-j]+6*j*beta**(j-1)*pz[i-j] for j in range(1,i+1))/i)
assert sum(dl)*2*eps<F(162,10**6)
# Add numerical arithmetic buffer 2e-8, Wilson tail and final ratio arithmetic.
rr=F(float(ratio)); bb=F(163,10**6)
lo=rr-bb;hi=rr+bb
print('native Wilson-only relative Z',Z0)
print('native joint positive Pf-Wilson relative Z proposal',Z1)
print('Wilson-weighted positive Pf mean interval',float(lo),float(hi),'quadrature nodes',len(W))
assert lo>F(98,100) and hi<F(102,100)
