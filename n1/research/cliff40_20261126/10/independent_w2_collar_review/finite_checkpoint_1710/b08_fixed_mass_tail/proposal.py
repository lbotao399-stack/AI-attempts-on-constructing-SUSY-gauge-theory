"""Exact c=1 normalizer fixtures + floating N2 transverse tangent proposal only."""
import argparse,json
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations, product
import numpy as np
from scipy.linalg import lu_factor,lu_solve
from test_transport_rank import native
def unit(t):
 t=Q(t,7)
 return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y+y*W+z*X-x*Z,w*Z+z*W+x*Y-y*X)
def star(q):return (q[0],-q[1],-q[2],-q[3])
def background(g,k):
 coords,fwd,_=g
 q={}
 for x,c in enumerate(coords):
  for mu in range(4):
   t=int(((x+11)*(mu+5+k)+3*(x^(mu+k))+3*k*x*x+7*mu)%17)-8
   u,v=unit(t)
   q[x,mu]=(0,u,v,0) if mu==0 and c[0]==1 else (u,0,0,v)
   assert sum(z*z for z in q[x,mu])==1
 witness=[]
 for x in range(16):
  for a,b in combinations(range(4),2):
   y,z=g[1][x,a],g[1][x,b]
   r=mul(mul(q[x,a],q[y,b]),mul(star(q[z,a]),star(q[x,b])))
   # A nontrivial rotation in the plane implies no transverse fixed section at all.
   if r[0]!=0 and r[3]!=0:
    witness.append((x,a,b,[str(x) for x in r]))
 assert len({(a,b) for _,a,b,_ in witness})>=3
 return q,witness
def mm(a,b):return np.einsum('ij,jk->ik',a,b,optimize=False)
def analyse(g,shifts,k):
 from ward_sample import GAMMA,PROJECTORS,G5
 q,wit=background(g,k)
 # Evaluate rotation from the exact field, then cast to binary64.  No Wilson sampler.
 U=np.array([[q[x,mu] for mu in range(4)] for x in range(16)],dtype=float)
 walk,R=shifts(U,g)
 H=np.eye(128,dtype=complex)*4
 F=np.kron(np.eye(16),np.kron(G5,np.eye(2)))
 for j in range(8):
  for x,y in enumerate(walk[j]):
   H[8*x:8*x+8,8*y:8*y+8]-=np.kron(PROJECTORS[j],R[j,x,:2,:2])
 assert np.max(np.abs(mm(H.conj().T,F)-mm(F,H)))<1e-12
 lu=lu_factor(H)
 def target(Y):
  Z=lu_solve(lu,Y.reshape(128,-1)).reshape(Y.shape)
  return Z
 def dY(x,a,axis):
  y=int(walk[2*a,x])
  o=np.array([[0,0,0],[0,0,-1],[0,1,0]]) if axis==0 else np.array([[0,0,1],[0,0,0],[-1,0,0]])
  dr=mm(o,R[2*a,x])
  Y=np.zeros((128,4),complex)
  Y[8*x:8*x+8]-=np.kron(PROJECTORS[2*a],dr[:2,2,None])/4
  Y[8*y:8*y+8]-=np.kron(PROJECTORS[2*a+1],dr.T[:2,2,None])/4
  return Y
 # Fixed deterministic link tangent dictionary. Not a search over gauge fields.
 ds=[(x,a,u) for x in (0,3,5,8,11,14) for a in range(4) for u in (0,1)]
 Ys=np.stack([dY(*d) for d in ds],axis=1)
 Zs=target(Ys)
 # Contractions share one factorization; shape [tangent,tangent,spin,spin].
 FY=np.einsum('ij,jta->ita',F,Ys,optimize=False)
 C=np.einsum('ita,isb->tsab', FY.conj(), Zs,optimize=False)
 C=np.einsum('ab,tsbc->tsac',G5,C,optimize=False)
 C=(C+C.transpose(1,0,2,3))/2
 Pp=(np.eye(4)+G5)/2;Pm=(np.eye(4)-G5)/2
 def info(K):
  tr=float(np.trace(K).real/4)
  h=float(np.trace(mm(G5,K)).real/4)
  ab=mm(mm(Pp,K),Pm)
  absB2=float(np.linalg.norm(ab)**2/2)
  return tr,h,absB2,h*h-absB2
 # Rank-two direction candidate: choose from exact real coefficient +/- 1, all singles and pairs.
 rows=[]
 for i in range(len(ds)):
  z=np.eye(4)/32-C[i,i]
  rows.append((info(z),[i],[1]))
 for i,j in combinations(range(len(ds)),2):
  for s in (1,-1):
   z=np.eye(4)/16-C[i,i]-C[j,j]-2*s*C[i,j]
   rows.append((info(z),[i,j],[1,s]))
 win=sorted(rows, key=lambda e:e[0][3],reverse=True)[:5]
 cv=[]
 for (tr,h,b,d),inds,p in win:
  cv.append(dict(directions=[ds[j] for j in inds],coefficients=p,mean_shift=tr,half_chirality=h,B_norm_sq=b,discriminant=d))
 occ=np.linalg.norm(mm(H,Zs.reshape(128,-1))-Ys.reshape(128,-1))
 return dict(field_index=k,exact_noncommuting_plane_count=len({(a,b) for _,a,b,_ in wit}),
     exact_witness=wit[:5],candidate_count=len(rows),float_rhs_residual=float(occ),highlights=cv)
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("frozen",type=Path);a=ap.parse_args()
 geometry,shifts=native(a.frozen);g=geometry(2)
 out=[analyse(g,shifts,k) for k in (0,1,2)]
 print(json.dumps(dict(results=out,scope="Exact field structure and c=1; floating K proposal only, no directed sign/rank claim"),indent=2))
if __name__=="__main__":main()

