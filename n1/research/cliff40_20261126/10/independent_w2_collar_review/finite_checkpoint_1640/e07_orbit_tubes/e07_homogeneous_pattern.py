from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import numpy as np, sys, json
p=Path(sys.argv[1]);sys.path.insert(0,str(p))
for name,d in [('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
 assert sha256((p/name).read_bytes()).hexdigest()==d
from ward_sample import GAMMA as G, BIVECTOR as B, PROJECTORS as PP
from wilson_gauge import adjoint, geometry, curvature
geo=geometry(6);ts=geo[0][:,0];m=float(-F(1,5184))
def quat(axis,e):
 e=F(e);q=[(1-e*e)/(1+e*e),F(0),F(0),F(0)];q[axis]=2*e/(1+e*e)
 assert sum(x*x for x in q)==1
 return np.array(q,dtype=float)
def evaluate(tt,axis,e,mu):
 U=np.zeros((6,4,4)); U[:,:,0]=1
 U[:,1]=quat(1,F(1,100));U[:,2]=quat(2,F(1,100))
 U[list(tt),mu]=quat(axis,e)
 R=adjoint(U)
 D=np.eye(72,dtype=complex)*(4+m)
 for t in range(6):
  I=slice(12*t,12*(t+1))
  for i in range(1,4):
   D[I,I]-=np.kron(PP[2*i],R[t,i])+np.kron(PP[2*i+1],R[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*(q+1));s=-1 if t==5 else 1
  D[I,J]-=s*np.kron(PP[0],R[t,0]);D[J,I]-=s*np.kron(PP[1],R[t,0].T)
 rhs=np.zeros((72,12),complex);rhs[:12]=np.eye(12)
 P=np.linalg.solve(D,rhs).reshape(6,4,3,4,3)
 C,_=curvature(U[ts],geo);C=C[::216]
 S=np.einsum('pi,pab->iab',C[0,3:],B[3:])
 J=[]; J_e=[]
 for t in [2,3]:
  df=R[t,0]@C[t+1].T-C[t].T
  L=np.einsum('ip,pab,bc->aic',df,B,G[0])
  old=np.einsum('ij,bjdq->bidq',R[t,0],P[t+1])-P[t]
  # Native EOM-reduced equivalent.
  plus=np.einsum('ab,bijc->aijc',PP[1],old+P[t])
  minus=np.einsum('ab,ij,bjdc->aidc',PP[1],R[t-1,0].T,P[t-1])
  same=(3+m)*P[t]
  for i in range(1,4):
   same-=np.einsum('ab,ij,bjdc->aidc',PP[2*i],R[t,i],P[t])
   same-=np.einsum('ab,ij,bjdc->aidc',PP[2*i+1],R[t,i].T,P[t])
  define=lambda dp:-np.trace(G[0]@np.einsum('aib,bidj,jdc->ac',L,dp,S)).real
  J.append(define(old));J_e.append(define(plus-minus+same))
 assert np.max(np.abs(np.array(J)-J_e))<1e-12
 return (J[0]-J[1])/2,P
