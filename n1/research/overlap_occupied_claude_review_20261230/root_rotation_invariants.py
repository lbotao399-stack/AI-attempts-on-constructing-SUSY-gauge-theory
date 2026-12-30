"""Independent exact finite pairing-invariant check for the Stationary factor."""
from itertools import combinations,permutations,product
import sympy as s
pairs=list(combinations(range(4),2)); ij=list(combinations(range(6),2))+[(i,i) for i in range(6)]
def parity(p): return (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
def matrix(p,sign):
 A=s.zeros(6)
 for t,(i,j) in enumerate(pairs):
  a,b=p[i],p[j]; v=sign[i]*sign[j]
  if a>b:a,b=b,a;v=-v
  A[pairs.index((a,b)),t]=v
 return A
gens=[]
# generator set: two-coordinate sign flips, even permutations, and a quarter turn.
for i,j in combinations(range(4),2):
 sign=[1]*4;sign[i]=sign[j]=-1;gens.append(matrix(tuple(range(4)),sign))
for p in permutations(range(4)):
 if parity(p)==1:gens.append(matrix(p,[1]*4))
gens.append(matrix((1,0,2,3),[-1,1,1,1]))
Q=[]
for i,j in ij:
 M=s.zeros(6); M[i,j]=M[j,i]=1;Q.append(M)
def equations(gs):
 cols=[]
 for M in Q:
  cols.append(s.Matrix.vstack(*[s.Matrix(list(g.T*M*g-M)) for g in gs]))
 return s.Matrix.hstack(*cols)
eq=equations(gens); ns=eq.nullspace(); assert len(ns)==2
H=s.zeros(6)
for i,(a,b) in enumerate(pairs):
 c,d=next((x,y) for x,y in pairs if not {x,y}&{a,b})
 H[pairs.index((c,d)),i]=parity((a,b,c,d))
for M in [s.eye(6),H]: assert eq*s.Matrix([M[i,j] for i,j in ij])==s.zeros(eq.rows,1)
ref=matrix((0,1,2,3),[-1,1,1,1])
assert ref.T*H*ref==-H
assert len(equations(gens+[ref]).nullspace())==1
print("PASS exact signed-permutation forms: proper invariant dimension 2 (I,*), full including reversal dimension 1 (I)")
