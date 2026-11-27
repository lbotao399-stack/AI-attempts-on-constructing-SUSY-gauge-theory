import itertools,time,json,hashlib,sys
from pathlib import Path
import numpy as np
from scipy.linalg.blas import dgemm
base=Path(__file__).resolve().parent.parent
wp=base/'legacy/ward_sample.py'
assert hashlib.sha256(wp.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(wp.parent))
from ward_sample import BIVECTOR
p=40961
assert all(p%d for d in range(2,203))
sqi=next(j for j in range(p) if j*j%p==p-1)
sqroots={j*j%p:j for j in range((p+1)//2)}
coords=list(itertools.product(range(6),repeat=3)); site={a:i for i,a in enumerate(coords)}
fw=np.array([[site[tuple((v+(k==a))%6 for k,v in enumerate(x))] for a in range(3)] for x in coords])
bw=np.argsort(fw,axis=0)
E=[i for i,x in enumerate(coords) if (x[1]+x[2])%2==0]
assert E[0]==0 and E[17]==35
def inv(x):return pow(int(x)%p,-1,p)
def qmult(q,r):
 a,*u=q;b,*v=r
 return np.r_[a*b-np.dot(u,v),a*np.asarray(v)+b*np.asarray(u)+np.cross(u,v)]%p
def qi(u):return u*np.array([1,-1,-1,-1])%p
def adj(q):
 w,x,y,z=map(int,q);v=np.array([x,y,z])
 return ((2*w*w-1)*np.eye(3,dtype='int64')+2*np.outer(v,v)+2*w*np.array([[0,-z,y],[z,0,-x],[-y,x,0]]))%p
q0=np.zeros((216,3,4),np.int64)
# Original stereographic spatial deck at t0 uses flattened n=6 4D site x equal to local x.
for x in range(216):
 for a in range(3):
  v=np.array([(19*x+5*(a+1)+7*j)%29-14 for j in range(3)])
  ss=v@v
  q0[x,a]=np.r_[1600-ss,80*v]*inv(1600+ss)%p
assert np.all(np.sum(q0*q0,axis=-1)%p==1)
def mm(a,b):
 # Every GEMM multiplication and every sum of absolute products integral and <2^53.
 assert a.ndim==2 and b.ndim==2 and a.shape[1]<=2592 and a.shape[1]*(p-1)**2<2**53
 return np.remainder(dgemm(1,a,b),p)
def solve_mod(A,R,bs=48):
 A=np.asarray(A,dtype=float,order='F').copy(order='F');R=np.asarray(R,dtype=float,order='F').copy(order='F')
 n=len(A); assert n<=2592
 det=1
 for i in range(0,n,bs):
  j=min(i+bs,n)
  for k in range(i,j):
   idx=np.flatnonzero(A[k:,k]); assert len(idx)>0
   t=k+int(idx[0])
   if t!=k:A[[k,t],:]=A[[t,k],:];R[[k,t],:]=R[[t,k],:];det=-det
   d=int(A[k,k]);det=det*d%p
   A[k+1:,k]=A[k+1:,k]*inv(d)%p
   A[k+1:,k+1:j]=(A[k+1:,k+1:j]-A[k+1:,k:k+1]*A[k:k+1,k+1:j])%p
  # Block row triangular solve via exact modular row updates.
  for k in range(i,j):
   if k+1<j:
    A[k+1:j,j:]=(A[k+1:j,j:]-A[k+1:j,k:k+1]*A[k:k+1,j:])%p
    R[k+1:j]=(R[k+1:j]-A[k+1:j,k:k+1]*R[k:k+1])%p
  if j<n:
   A[j:,j:]=(A[j:,j:]-mm(A[j:,i:j],A[i:j,j:]))%p
   R[j:]=(R[j:]-mm(A[j:,i:j],R[i:j]))%p
 for i in range(n-1,-1,-1):
  v=mm(A[i:i+1,i+1:],R[i+1:]) if i+1<n else 0
  R[i]=(R[i]-v)*inv(A[i,i])%p
 return R,det%p
a_small=np.array([[0,11,17,9],[5,13,21,30],[18,4,7,2],[3,5,11,6]])
L_small=np.array([[1],[7],[3],[9]])
r_small,det_small=solve_mod(a_small,L_small,bs=2)
eval_det=0
for perm in itertools.permutations(range(4)):
 sign=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
 eval_det+=sign*int(np.prod([a_small[i,perm[i]] for i in range(4)]))
assert det_small==eval_det%p and np.array_equal(mm(a_small,r_small),L_small)
tri=[(0,1,3),(0,3,6),(0,1,212),(0,210,216),(0,1,210),(0,216,426)]
which=sorted(set(sum(map(list,tri),[])))
q=1296
def load_native(u):
 W=np.eye(q,dtype=np.int64)*4; pr=np.zeros((q,q),np.int64);pi=pr.copy()
 pairs=[np.diag([1,-1]),-np.eye(2,dtype=np.int64),-np.array([[0,1],[1,0]])]
 for x,a in itertools.product(range(216),range(3)):
  y=fw[x,a];X=slice(6*x,6*x+6);Y=slice(6*y,6*y+6);Rot=adj(u[x,a])
  b=np.kron(np.eye(2,dtype=np.int64),Rot)*inv(2)
  W[X,Y]-=b; W[Y,X]-=b.T
  d=np.kron(pairs[a],Rot)*inv(2)
  M=pr if a==1 else pi; M[X,Y]+=d;M[Y,X]-=d.T
 P=(pr+sqi*pi)%p
 Pd=(pr.T-sqi*pi.T)%p
 H=np.block([[W,Pd],[P,-W]])%p
 row=np.zeros((216,2,3),np.int64); evenrow=row.copy()
 for k,(a,b) in enumerate(((0,1),(0,2),(1,2))):
  ss=[(a,1),(b,1),(a,-1),(b,-1)]
  vc=BIVECTOR[k+3,0,:2].conj()
  sk=(vc.real.astype(np.int64)+sqi*vc.imag.astype(np.int64))%p
  for x in range(216):
   for r in range(4):
    z=x;g=np.array([1,0,0,0]); touches=False
    for aa,sg in ss[r:]+ss[:r]:
     if sg>0:
      touches |= aa==0 and z in (0,35)
      g=qmult(g,u[z,aa]);z=fw[z,aa]
     else:
      z=bw[z,aa];touches |= aa==0 and z in (0,35)
      g=qmult(g,qi(u[z,aa]))
    assert z==x
    part=np.outer(sk,g[1:])*inv(2)
    row[x]=(row[x]+part)%p
    if not touches:evenrow[x]=(evenrow[x]+part)%p
 rhs=np.zeros((2*q,2+len(which)),np.int64);rhs[:q,0]=row.reshape(q);rhs[:q,1]=evenrow.reshape(q)
 for k,w in enumerate(which):rhs[q+w,k+2]=1
 return H,rhs
tic=time.monotonic();results=[]
for a,b in ((0,0),(1,0),(0,1),(1,1)):
 u=q0.copy()
 if a:u[0,0]=np.array([1,1,-1,1])*inv(2)%p
 if b:u[35,0]=np.array([1,-1,1,-1])*inv(2)%p
 H,R=load_native(u);S,D=solve_mod(H,R)
 assert np.array_equal(mm(H,S),R)
 assert D in sqroots and D!=0
 Z=S[:q,:2].astype(np.int64).T
 Q=S[:q,2:].astype(np.int64)
 assert np.all((Q[which]+Q[which].T)%p==0)
 cs=[[int((Q[i,which.index(j)]*z[k]-Q[i,which.index(k)]*z[j]+Q[j,which.index(k)]*z[i])%p) for i,j,k in tri] for z in Z]
 results.append((D,sqroots[D],cs))
witness=[[],[]]
for d in (0,1):
 for i,tr in enumerate(tri):
  terms=[r[1]*r[2][d][i]%p for r in results]
  vals=[sum(s*t for s,t in zip(sig,terms))%p for sig in itertools.product((-1,1),repeat=4)]
  if all(vals):witness[d].append([tr,terms,sorted(set(vals))])
assert all(witness)
print(json.dumps({'prime':p,'imaginary_unit':sqi,'four_exact_modular_results':results,'nonzero_contrasts_full_and_center_even':witness,'full_native_Nambu_dimension':2*q,'all_exact_residuals_zero':True,'wall_sec':time.monotonic()-tic}))
