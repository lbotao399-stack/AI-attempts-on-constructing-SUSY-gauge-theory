
import numpy as np, scipy.sparse as sp, sympy as sy
def inv(A,p):
 A=np.concatenate((A.copy(),np.eye(len(A),dtype=np.int64)),axis=1)%p
 for i in range(len(A)):
  k=next((j for j in range(i,len(A)) if A[j,i]),None)
  if k is None:return None
  A[[i,k]]=A[[k,i]]; A[i]=A[i]*pow(int(A[i,i]),-1,p)%p
  for j in range(len(A)):
   if j!=i:A[j]=(A[j]-A[j,i]*A[i])%p
 return A[:,len(A):]
def mat(N,t,p,g):
 z=pow(g,(p-1)//(N*N),p); i=pow(g,(p-1)//4,p)
 sx=np.array([[0,1],[1,0]],np.int64);syy=np.array([[0,-i],[i,0]],np.int64)
 s3=np.array([[1,0],[0,-1]],np.int64);eye=np.eye(2,dtype=np.int64);rows=[];cols=[];data=[]
 def add(x,y,xx,yy,B):
  s=((y%N)*N+(x%N))*2;j=((yy%N)*N+(xx%N))*2
  for a in range(2):
   for b in range(2):
    if B[a,b]%p: rows.append(s+a);cols.append(j+b);data.append(int(B[a,b]%p))
 def U(mu,x,y):
  e=-t*N*(y%N) if mu==0 and x%N==N-1 else (t*(x%N) if mu==1 else 0)
  return pow(z,e%(N*N),p)
 for y in range(N):
  for x in range(N):
   add(x,y,x,y,s3)
   for mu,S in enumerate([sx,syy]):
    dx,dy=(1,0) if mu==0 else (0,1)
    add(x,y,x+dx,y+dy, -(s3@(eye-S))*((U(mu,x,y)*((p+1)//2))%p))
    add(x,y,x-dx,y-dy, -(s3@(eye+S))*((pow(U(mu,x-dx,y-dy),-1,p)*((p+1)//2))%p))
 return sp.csr_matrix((np.array(data,np.int64),(rows,cols)),shape=(2*N*N,2*N*N))
def trial(H,sites,p):
 n=H.shape[0]; rnk=2*len(sites)
 if n%rnk: return -1
 ids=np.array([2*i+j for i in sites for j in range(2)])
 V=np.zeros((n,rnk),np.int64);V[ids,np.arange(rnk)]=1;W=V.T.copy();Vp=Wp=None
 HT=H.T.tocsr();dig=1
 for j in range(1,n//rnk):
  R=H@V%p;L=(HT@W.T).T%p;A=W@R%p
  if Vp is not None:
   PR=Wp@R%p;PL=L@Vp%p;R=(R-Vp@PR)%p;L=(L-PL@Wp)%p
  R=(R-V@A)%p;L=(L-A@W)%p;G=L@R%p;Gi=inv(G,p)
  if Gi is None:return (rnk*j,dig)
  if not np.array_equal(W@R%p,np.zeros_like(G)) or not np.array_equal(L@V%p,np.zeros_like(G)):raise RuntimeError("orthogonality")
  dg=1;T=G.copy()
  for a in range(rnk):
   i=next(i for i in range(a,rnk) if T[i,a])
   if i!=a:T[[i,a]]=T[[a,i]];dg=-dg
   d=int(T[a,a]);dg=dg*d%p
   for b in range(a+1,rnk):T[b]=(T[b]-T[b,a]*pow(d,-1,p)*T[a])%p
  dig=dig*dg%p
  Vp,V=V,R;Wp,W=W,Gi@L%p
 return (n,dig)

TABLE=[(30,1,100801,11,[1],63624),(30,1,101701,2,[1],41964),(32,1,101377,5,[1],74154),
 (42,2,100549,2,[0,1],47674),(66,4,100189,2,[0,1],9040),
 (72,5,103681,11,[1],67030),(78,7,115597,2,[1],39652),(96,1,101377,5,[0,1],15572)]
for N,k,p,g,sites,dig in TABLE:
 assert sy.isprime(p) and (p-1)%(N*N)==0
 assert all(pow(g,(p-1)//v,p)!=1 for v in sy.factorint(p-1))
 # All dense integer accumulations fit signed int64 exactly.
 assert max(2*N*N*(p-1)**2,(p-1)**3)<2**63
 for t in [2*k,-2*k]:
  H=mat(N,t,p,g)
  rank,ds=trial(H,sites,p)
  assert (rank,ds)==(2*N*N,dig), (N,t,sites,rank,ds)
  print(N,k,p,g,t,sites,rank,ds,flush=True)
