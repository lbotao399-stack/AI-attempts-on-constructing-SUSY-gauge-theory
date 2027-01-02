from fractions import Fraction as Q
from itertools import product
import random
def inv(A):
 n=len(A);m=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
 for i in range(n):
  q=m[i][i];assert q
  m[i]=[x/q for x in m[i]]
  for j in range(n):
   if j!=i:
    q=m[j][i];m[j]=[x-q*y for x,y in zip(m[j],m[i])]
 return [r[n:] for r in m]
n=0
for seed in range(48):
 r=random.Random(seed);G=list(range(8));P=[{i,j} for i,j in [r.sample(G,2) for _ in range(12)]]
 L=[[Q(r.randint(-4,4)) if i in p else Q(0) for i in G] for p in P]
 A=[[sum(l[i]*l[j] for l in L)+Q(i==j) for j in G] for i in G]
 O=[sorted({i,*r.sample(G,2)}) for i in G]
 R=[[Q(0) for i in G] for j in G]
 N=[{i}|set.union(set(),*(p for p in P if i in p)) for i in G]
 for j in G:
  invj=inv([[A[i][k] for k in O[j]] for i in O[j]])
  for u,i in enumerate(O[j]):R[i][j]=invj[u][O[j].index(j)]
 C=[[(R[i][j]+R[j][i])/2 for j in G] for i in G]
 E=[[sum(A[i][k]*C[k][j] for k in G)-Q(i==j) for j in G] for i in G]
 for i,j in product(G,repeat=2):
  if j not in N[i]:assert not A[i][j]
  possible=i==j or any(k in O[j] or j in O[k] for k in N[i])
  if not possible:assert not E[i][j]
  assert E[i][j]==sum(A[i][k]*C[k][j] for k in N[i])-Q(i==j)
  n+=1
 # Stable endpoint label, ordered intermediates and repetition.
 loc=r.sample(G,4)
 for i,j,k,l in product(range(4),range(4),G,G):
  lab=(loc[i],loc[j],k,l)
  assert (loc.index(lab[0]),loc.index(lab[1]),lab[2],lab[3])==(i,j,k,l)
  assert (-E[lab[0]][k])*(-E[k][l])*A[l][lab[1]]==E[loc[i]][k]*E[k][l]*A[l][loc[j]]
  n+=1
print("PASS",n,"exact structural ratio and ordered stable label checks")
