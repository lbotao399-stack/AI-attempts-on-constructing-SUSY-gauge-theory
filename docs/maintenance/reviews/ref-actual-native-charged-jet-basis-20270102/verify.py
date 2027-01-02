from itertools import product
import random
import sympy as s
rng=random.Random(1639)
J=s.Matrix([[0,1],[-1,0]])
for sign in [-1,1]:
 C=s.kronecker_product(sign*J,s.eye(3))
 assert (sum(C[i,j]*(2*C[i,j]) for i,j in product(range(6),repeat=2))/12)==1
checks=0
for _ in range(64):
 K0=s.kronecker_product(rng.randint(-9,9)*J,s.eye(3))
 M=[s.kronecker_product(s.Matrix(2,2,lambda i,j:rng.randint(-9,9)),s.eye(3)) for _ in range(4)]
 z=(0,0,0,0); e=[tuple(int(i==j) for i in range(4)) for j in range(4)]
 K={(z,z):K0-sum([m-m.T for m in M],s.zeros(6))}
 for a in range(4):
  K[(e[a],z)]=M[a]; K[(z,e[a])]=-M[a].T
 for (x,y),m in K.items():assert K[y,x]==-m.T
 assert sum(K.values(),s.zeros(6))==K0
 for a in range(4):
  assert sum([x[a]*m for (x,y),m in K.items()],s.zeros(6))==M[a]
  assert sum([y[a]*m for (x,y),m in K.items()],s.zeros(6))==-M[a].T
 checks+=9+4*2+1
print('PASS',checks,'exact same-side local skew/moment identities, plus both physical normalization signs')
