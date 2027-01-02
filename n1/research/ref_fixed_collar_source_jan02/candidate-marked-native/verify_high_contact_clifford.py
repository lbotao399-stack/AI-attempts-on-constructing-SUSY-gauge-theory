import sympy as s
from itertools import combinations
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
G5=s.diag(1,1,-1,-1); E=s.eye(4)
assert g[0]*g[1]*g[2]*g[3]==G5
pairs=list(combinations(range(4),2)); K=[g[i]*g[j] for i,j in pairs]
def ext(D,i,j,k,l):
 if i==j or k==l:return 0
 return (1 if i<j else -1)*(1 if k<l else -1)*D[pairs.index(tuple(sorted((i,j)))),pairs.index(tuple(sorted((k,l))))]
n=0
for a in range(6):
 for b in range(a,6):
  D=s.zeros(6);D[a,b]=D[b,a]=1
  T=s.Matrix(4,4,lambda mu,nu:2*sum(ext(D,mu,i,nu,i) for i in range(4))-(s.trace(D) if mu==nu else 0))
  assert T.T==T and s.trace(T)==0
  P=sum(D[p,q]*s.LeviCivita(*pairs[p],*pairs[q]) for p in range(6) for q in range(6))
  for mu in range(4):
   # Variation index row, current output col, exactly transposed.
   direct1=sum((D[p,q]*K[q]*C*(K[p]*g[mu]).T for p in range(6) for q in range(6)),s.zeros(4))
   direct2=sum((D[p,q]*K[q]*C*(g[mu]*K[p]).T for p in range(6) for q in range(6)),s.zeros(4))
   exp1=sum((T[mu,nu]*g[nu] for nu in range(4)),s.zeros(4))*C
   exp2=(-s.trace(D)*E+P*G5)*g[mu]*C
   assert s.simplify(direct1-exp1)==s.zeros(4)
   assert s.simplify(direct2-exp2)==s.zeros(4)
   n+=2
print("PASS",n,"exact Clifford contractions on all 21 symmetric six-face matrix basis elements; both ordered gamma rows, signed-face trace/stress and disjoint pseudoscalar")
