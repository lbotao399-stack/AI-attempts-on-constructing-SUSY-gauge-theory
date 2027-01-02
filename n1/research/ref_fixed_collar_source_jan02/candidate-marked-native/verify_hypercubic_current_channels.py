import numpy as np
import sympy as s
from itertools import combinations
P=1009
ii=next(x for x in range(P) if x*x%P==P-1)
assert s.isprime(P) and ii*ii%P==P-1
print("Gaussian specialization i ->",ii,"at prime",P)
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
pairs=list(combinations(range(4),2)); eye=s.eye(4)
G=s.Matrix.hstack(*[2*g[r]*g[t] for r,t in pairs])
J1=s.Matrix.vstack(*[s.Matrix.hstack(*[2*g[r]*g[t]*g[mu] for r,t in pairs]) for mu in range(4)])
p1=J1.H*J1/32;p2=G.H*G/24;p0=s.eye(24)-p1-p2
chir=s.diag(*([1,1,0,0]*6))
# S gamma_i S^-1 = -gamma_j for S=I+gi gj, gamma_j-> gamma_i
reps=[]
for i,j in [(0,1),(1,2),(2,3)]:
 V=s.eye(4);V[i,i]=0;V[j,j]=0;V[i,j]=1;V[j,i]=-1
 S=eye+g[i]*g[j]
 for mu in range(4):assert s.simplify(S*g[mu]*S.inv()-sum((V[r,mu]*g[r] for r in range(4)),s.zeros(4)))==s.zeros(4)
 W=s.Matrix(6,6,lambda k,l:V.extract(pairs[k],pairs[l]).det())
 R=s.kronecker_product(W,S);reps.append(R)
 for B in [p1,p2,p0,chir]:assert s.simplify(B*R-R*B)==s.zeros(24)
def entry(c):
 re,im=s.expand(c).as_real_imag()
 def mod(x):return int(x.p)%P*pow(int(x.q)%P,-1,P)%P
 return (mod(re)+ii*mod(im))%P
E=np.eye(24,dtype=np.int64)
A=np.concatenate([np.kron(E,np.array(R.applyfunc(entry)).astype(np.int64))-np.kron(np.array(R.T.applyfunc(entry)).astype(np.int64),E) for R in reps],axis=0)%P
piv=0
for j in range(A.shape[1]):
 rs=np.flatnonzero(A[piv:,j])
 if not len(rs):continue
 r=piv+rs[0]
 A[[piv,r]]=A[[r,piv]]
 A[piv]=A[piv]*pow(int(A[piv,j]),-1,P)%P
 rows=A[piv+1:,j].copy()
 A[piv+1:]=(A[piv+1:]-rows[:,None]*A[piv,None,:])%P
 piv+=1
assert piv==570
print("proper quarter-turn commutant rank mod",P,":",piv,"dimension <=",576-piv)
print("channel chirality ranks",[(x*chir).trace() for x in [p1,p2,p0]],[(x*(s.eye(24)-chir)).trace() for x in [p1,p2,p0]])
