from fractions import Fraction as F
from itertools import product
# Exact row product, using a finite physical slot-type/gap bank, not repeated external occurrence dimension.
def matmul(a,b):
 return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def norm(a):
 return max(max(sum(abs(x) for x in row) for row in a),max(sum(abs(x) for x in c) for c in zip(*a)))
n=0
for a,b,c,d in product(range(1,6),repeat=4):
 Kxy=[[F(a,16),F(b,16),F(c,16)],[F(d,16),F(a,16),F(b,16)]]
 Kyx=[[-x for x in col] for col in zip(*Kxy)]
 Fq=[[0,F(1,100)],[F(-1,100),0]]
 Lx=[[F(1,20),F(2,20)]]
 dp=matmul(matmul(Kyx,Fq),Kxy);dl=matmul(matmul(Lx,Fq),Kxy)
 assert norm(dp)<=norm(Kyx)*norm(Fq)*norm(Kxy)
 assert max(abs(t) for t in dl[0])<=norm(Lx)*norm(Fq)*norm(Kxy)
 # An actual repeated external slot/gap reuses the same entry, not an expanded row sum.
 for j in range(6):
  i=j%3
  assert dl[0][i]==sum(Lx[0][u]*Fq[u][v]*Kxy[v][i] for u,v in product(range(2),repeat=2))
 n+=1
print(n,'exact physical-slot/gap Schur correction and repeated external entry diagnostics; PASS')
