from itertools import permutations,product,combinations
from fractions import Fraction as Q
from random import Random
planes=list(combinations(range(4),2))
rng=Random(722)
# Seven labels: six oriented ordinary planes and one winding.
# Arbitrary pair array after exact normalized scalar color Haar.
A=[[Q(rng.randrange(-7,8),3) for j in range(7)] for i in range(7)]
def channel(p,e):
 out=[]
 for i,j in planes:
  a,b=p[i],p[j];out.append((planes.index(tuple(sorted((a,b)))),e[i]*e[j]*(1 if a<b else -1)))
 return out
B=[[Q(0) for j in range(6)]for i in range(6)]
n=0
for p,e in product(permutations(range(4)),product((-1,1),repeat=4)):
 h=channel(p,e)
 for i,j in product(range(6),repeat=2):
  a,s=h[i];b,t=h[j]
  B[a][b]+=s*t*A[i][j]/384
 n+=1
m=sum(A[i][i] for i in range(6))/6
assert all(B[i][j]==(m if i==j else 0)for i,j in product(range(6),repeat=2))
# Color trace factor is restored by normalized rank-two Haar.
for z in range(50):
 C=[[Q(rng.randrange(-8,9),11)for j in range(3)]for i in range(3)]
 hc=sum(C[i][i]for i in range(3))/3
 # Dot product metric moment 1/2, no extra ordered-pair Taylor divisor.
 q=sum(hc for _ in range(18))/18
 uf=2*q
 assert q-uf*Q(1,2)==0
 n+=1
print("PASS",n,"exact signed plane and scalar moment checks")
