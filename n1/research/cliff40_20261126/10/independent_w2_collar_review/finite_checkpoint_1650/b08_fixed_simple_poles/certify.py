"""Exact rational a posteriori sign of reduced K discriminant; one N2 four-RHS solve."""
import sys,hashlib,json
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
from collections import defaultdict
import numpy as np
from scipy.linalg import lu_factor,lu_solve
from test_transport_rank import native
from proposal import background,mul,star
from native_cofactor_bridge import g,G
def asg(z):return g((Q(float(z.real)),Q(float(z.imag))))
def conj(z):return G(z.re,-z.im)
def ab1(z):return abs(z.re)+abs(z.im)
def matmul(a,b):
 return [[sum((x*y for x,y in zip(row,col)),g(0)) for col in zip(*b)] for row in a]
def dagger(a):return [[conj(z) for z in col] for col in zip(*a)]
def scale(a,s):return [[s*x for x in row] for row in a]
def exact_rot(q):
 w,*v=q;x,y,z=v
 S=[[0,-z,y],[z,0,-x],[-y,x,0]]
 return [[(2*w*w-1)*(i==j)+2*v[i]*v[j]+2*w*S[i][j] for j in range(3)] for i in range(3)]
def transpose(x):return list(map(list,zip(*x)))
def main():
 geometry,_=native(Path(sys.argv[1]));geo=geometry(2)
 from ward_sample import PROJECTORS,G5
 pro=[[[asg(z) for z in row] for row in stack] for stack in PROJECTORS]
 G5=[[asg(z) for z in row] for row in G5]
 coords,fw,bw=geo
 q,wit=background(geo,1)
 rows=[defaultdict(G) for _ in range(128)]
 Y=[[g(0) for _ in range(4)] for _ in range(128)]
 for i in range(128):rows[i][i]=g(4)
 S=[[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]]]
 selected={(5,2):(0,1),(8,2):(1,-1)}
 for x,a in q:
  y=int(fw[x,a]);sign=-1 if a==0 and coords[x,0] else 1
  R=exact_rot(q[x,a]);R=[[sign*z for z in r] for r in R]
  assert R[2][2]==1 and R[0][2]==R[1][2]==R[2][0]==R[2][1]==0
  for i,j,c,d in product(range(4),range(4),range(2),range(2)):
   rows[8*x+2*i+c][8*y+2*j+d]-=pro[2*a][i][j]*R[c][d]
   rows[8*y+2*i+c][8*x+2*j+d]-=pro[2*a+1][i][j]*R[d][c]
  if (x,a) in selected:
   h,s=selected[x,a];T=[[sum(S[h][i][k]*R[k][j]*s for k in range(3)) for j in range(3)] for i in range(3)]
   for i,j,c in product(range(4),range(4),range(2)):
    Y[8*x+2*i+c][j]-=pro[2*a][i][j]*T[c][2]/4
    Y[8*y+2*i+c][j]-=pro[2*a+1][i][j]*T[2][c]/4
 # Plaquette Gram in transverse colors. Both link words and quaternions exact.
 floors=[]
 for x in range(16):
  v=Q(0)
  for i,j in combinations(range(4),2):
   path=[(i,1),(j,1),(i,-1),(j,-1)]
   for h in range(4):
    p=x;u=(1,0,0,0)
    for k,d in path[h:]+path[:h]:
     if d==1:u=mul(u,q[p,k]);p=int(fw[p,k])
     else:p=int(bw[p,k]);u=mul(u,star(q[p,k]))
    assert p==x and u[1]==u[2]==0 and sum(z*z for z in u)==1
    v+=4*u[3]**2
  floors.append(v/192)
 gap=min(floors)
 assert gap>Q(1,50)
 # One floating factor, then exact Gaussian-rational residual under actual q.
 def cx(z):return complex(float(z.re),float(z.im))
 H=np.zeros((128,128),complex)
 for i,row in enumerate(rows):
  for j,z in row.items():H[i,j]=cx(z)
 yy=np.asarray([[cx(z) for z in row] for row in Y])
 if len(sys.argv)==3:
  fname=Path(sys.argv[2])
  assert hashlib.sha256(fname.read_bytes()).hexdigest()=="defbb01306241ef64c9f463d58f5c10c9d379554b609024ad31b41d3840633dc"
  xx=np.load(fname,allow_pickle=False)
 else:
  fname=Path("chosen_solution.npy")
  xx=lu_solve(lu_factor(H),yy)
  np.save(fname,xx,allow_pickle=False)
 assert xx.shape==(128,4) and xx.dtype==np.dtype("complex128") and np.isfinite(xx).all()
 X=[[asg(z) for z in row] for row in xx]
 residual=sum((ab1(sum((z*X[j][k] for j,z in rows[i].items() if z),g(0))-Y[i][k])
               for i,k in product(range(128),range(4))),Q(0))
 yupper=sum((ab1(z) for row in Y for z in row),Q(0))
 assert residual<Q(1,10**12) and yupper<10
 epsilon=yupper*residual/gap
 assert epsilon<Q(1,10**8)
 # Approximate reduced K assembled exactly from saved dyadics.  K_true-K has Frobenius<=epsilon.
 FY=[]
 for x in range(16):
  for i,c in product(range(4),range(2)):
   FY.append([sum((G5[i][j]*Y[8*x+2*j+c][k] for j in range(4)),g(0)) for k in range(4)])
 Z=matmul(G5,matmul(dagger(FY),X))
 K=[[g(Q(i==j,16))-Z[i][j] for j in range(4)] for i in range(4)]
 mean=sum(z.re for z in [K[i][i] for i in range(4)])/4
 chir=sum(matmul(G5,K)[i][i].re for i in range(4))/4
 I4=[[g(int(i==j)) for j in range(4)] for i in range(4)]
 Pp=[[scale([[I4[i][j]+G5[i][j]]],Q(1,2))[0][0] for j in range(4)] for i in range(4)]
 Pm=[[I4[i][j]-Pp[i][j] for j in range(4)] for i in range(4)]
 B=matmul(Pp,matmul(K,Pm))
 b2=sum(z.re*z.re+z.im*z.im for v in B for z in v)/2
 # Use slightly outward rational bounds so no sqrt is needed.
 hl,bu=Q(1,1500),Q(1,4000)
 assert abs(chir)-epsilon>hl and abs(chir)+epsilon<Q(1,1400)
 assert b2<(bu-epsilon)**2 and bu>epsilon
 assert Q(654,10000)<mean-epsilon and mean+epsilon<Q(656,10000)
 delta=hl*hl-bu*bu
 assert delta>0
 out=dict(q_pin=hashlib.sha256(json.dumps({str(k):list(map(str,v)) for k,v in q.items()},sort_keys=True).encode()).hexdigest(),
  candidate=[[5,2,0,1],[8,2,1,-1]],transverse_gap_approx=float(gap),transverse_gap_strict_lower="1/50",
  exact_relative_residual_l1_approx=float(residual),error_Frob_approx=float(epsilon),
  mean_approx=float(mean),half_chirality_approx=float(chir),B2_approx=float(b2),
  half_abs_chirality_floor=str(hl),B_fro_scaled_upper=str(bu),Delta_lower=str(delta),Delta_lower_approx=float(delta),
  saved_four_rhs_sha=hashlib.sha256(fname.read_bytes()).hexdigest())
 print(json.dumps(out,indent=2))
if __name__=='__main__':main()

