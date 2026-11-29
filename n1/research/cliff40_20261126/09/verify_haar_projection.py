import sympy as s
from itertools import product, combinations
I=list(product(range(3),repeat=4))
M=s.Matrix([[int(i==j and k==l), int(i==k and j==l), int(i==l and j==k)] for i,j,k,l in I])
G=M.T*M
P=M*G.inv()*M.T
assert P==P.T and P*P==P
print("Gram =",G.tolist())
print("Gram inverse =",G.inv().tolist())
rows=[sum(abs(P[i,j]) for j in range(81)) for i in range(81)]
print("row l1 distribution:", {str(v):rows.count(v) for v in sorted(set(rows))})
assert max(rows)==s.Rational(9,5)
print("operator l1 norm=",max(rows))
# k=2 and k=3 invariant bases.
for k in (0,1,2,3):
 t=list(product(range(3),repeat=k))
 if k==0:P1=s.ones(1,1)
 elif k==1:P1=s.zeros(3)
 else:
  V=s.Matrix([int(x[0]==x[1]) if k==2 else int(s.LeviCivita(*x)) for x in t])
  P1=V*(V.T*V).inv()*V.T
 norm=max(sum(abs(P1[i,j]) for i in range(len(t))) for j in range(len(t)))
 print("active k",k,"canonical l1",norm)
 assert norm<=1
# Exact invariance subspace from three infinitesimal rotations in each active tensor power.
# Rational matrices only, no floating sampling.
def invariants(k):
 if not k:return 1
 gens=[s.Matrix([[0,-1,0],[1,0,0],[0,0,0]]),s.Matrix([[0,0,-1],[0,0,0],[1,0,0]]),s.Matrix([[0,0,0],[0,0,-1],[0,1,0]])]
 mats=[]
 for J in gens:
  A=s.zeros(3**k)
  for a in range(k):
   A+=s.kronecker_product(s.eye(3**a),J,s.eye(3**(k-a-1)))
  mats.append(A)
 return 3**k-s.Matrix.vstack(*mats).rank()
for k,d in enumerate([1,0,1,1,3]):
 got=invariants(k)
 print("active k",k,"Lie invariant dim",got)
 assert got==d
# Negative control: independent averaging two charged spin factors kills each individually,
# while their common (diagonal group) averaging retains dot product.
V=s.Matrix([int(i==j) for i,j in product(range(3),repeat=2)])
P2=V*(V.T*V).inv()*V.T
e=s.eye(9)[:,0]
common=P2*e
ind=s.kronecker_product(s.zeros(3),s.zeros(3))*e
assert common!=ind and common==V/3 and ind==s.zeros(9,1)
print("common vs separate projection",list(common),list(ind))
# Occupation pattern: k= number spin groups with degree 1 or 2. k=4 implies n>=4.
for rs in product(range(4), repeat=4):
 n=sum(rs);k=sum(r in (1,2) for r in rs)
 # Compare rational fourth powers only.
 bound=s.Rational(9,5) if k==4 else s.Integer(1)
 assert bound**4<=s.Rational(9,5)**n
print("radius bound verified at all 4^4=256 local occupation patterns")
