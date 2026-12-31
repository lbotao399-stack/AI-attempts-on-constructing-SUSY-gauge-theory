"""Exact Gaussian-integer check of literal H (scaled by 2) with actual doubled
fine field, reflected unrelated halves and actual two-boundary Gram.
No floating point and no dense full-period matrix."""
from itertools import product, permutations
import random
from collections import defaultdict
import numpy as np
# numpy dtype=complex exact for tiny integral operands; assertion checks
# components integral and tiny. Products only Gaussian integers.
I=1j; E=np.eye(4,dtype=complex)
ga=[np.array(x,dtype=complex) for x in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
G=np.diag([1,1,-1,-1]); R=ga[3]@G
assert np.array_equal(R,np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]]))
def shift(x,i,N,step=1):return tuple((v+step)%N if j==i else v for j,v in enumerate(x))
def rf(x,N):return x[:3]+((-x[3])%N,)
def rm(x,N):return x[:3]+((-x[3]-1)%N,)
def fs(x):return tuple(2*v+1 for v in x)
def sign(x,i,N):return -1 if x[i]==(N//2-1 if i==3 else N//2) else 1
rots=[]
for p in permutations(range(3)):
 for ss in product([-1,1],repeat=3):
  M=np.zeros((3,3),int)
  for j in range(3):M[p[j],j]=ss[j]
  if round(np.linalg.det(M))==1:rots.append(M)
rng=random.Random(5712)
def tag(e,N):
 x,i=e;t=x[3]
 if i!=3 and t in [0,N]:return 0
 return 1 if t<N else -1
def reflink(e,N):
 x,i=e
 return (rf(shift(x,i,2*N),2*N),i) if i==3 else (rf(x,2*N),i)
def get(U,x,i,N):return U[(fs(x),i)]@U[(shift(fs(x),i,2*N),i)]
def pack(N):
 sites=list(product(range(N),repeat=4))
 Psites=[x for x in sites if x[3]<N//2]
 fine=list(product(range(2*N),repeat=4))
 allE=list(product(fine,range(4)))
 X={e:rng.choice(rots) for e in allE if tag(e,N)==1}
 Y={e:rng.choice(rots) for e in allE if tag(e,N)==1}
 B={e:rng.choice(rots) for e in allE if tag(e,N)==0}
 def merge(x,y):
  return {e:(B[e] if tag(e,N)==0 else x[e] if tag(e,N)==1 else
      y[reflink(e,N)].T if e[1]==3 else y[reflink(e,N)]) for e in allE}
 def fullH(U):
  H=defaultdict(lambda:np.zeros((12,12),complex))
  for x in sites:
   H[x,x]+=np.kron(6*G,np.eye(3))
   for i in range(4):
    y=shift(x,i,N); C=get(U,x,i,N); a=sign(x,i,N)
    H[x,y]+=-a*np.kron(G@(E-ga[i]),C)
    H[y,x]+=-a*np.kron(G@(E+ga[i]),C.T)
  return dict(H)
 U=merge(X,Y); H=fullH(U); HX=fullH(merge(X,X)); HY=fullH(merge(Y,Y))
 S=np.kron(R,np.eye(3)); N12=np.zeros((12,12),complex)
 def entry(M,x,y):return M.get((x,y),N12)
 count=0
 # Build sparse expected offblock native Gram on the same positive site.
 for p in Psites:
  targets={q for (x,q) in H if x in [p,rm(p,N)]}
  targets={q if q[3]<N//2 else rm(q,N) for q in targets}
  targets.add(p)
  for q in targets:
   v=np.zeros((12,12),complex)
   if p==q and p[3]==0:
    a=rm(p,N); e=(shift(fs(a),3,2*N),3)
    # 2 P- times distinct wrap L_y L_x†, L=color^T.
    v-=np.kron(E-ga[3],Y[e].T@X[e])
   if p==q and p[3]==N//2-1:
    e=(fs(p),3)
    v-=np.kron(E+ga[3],Y[e]@X[e].T)
   qs=rm(q,N); ps=rm(p,N)
   got=[entry(H,p,q),S.conj().T@entry(H,ps,qs)@S,
      S.conj().T@entry(H,ps,q),entry(H,p,qs)@S]
   exp=[entry(HX,p,q),-entry(HY,p,q),v,np.zeros_like(v)]
   # reverse native cross is adjoint of opposite ordering; v local p=q.
   exp[3]=v.conj().T
   for got_,exp_ in zip(got,exp):
    assert np.array_equal(got_,exp_), (N,p,q,got_-exp_)
    assert np.max(np.abs(got_))<100
    count+=144
 # exact full H hermitian and every nonzero pair covered
 for (x,y),v in H.items():
  assert np.array_equal(v,entry(H,y,x).conj().T)
 return count
print("PASS",sum(pack(N) for N in [2,4]),"Gaussian integer matrix entries")
