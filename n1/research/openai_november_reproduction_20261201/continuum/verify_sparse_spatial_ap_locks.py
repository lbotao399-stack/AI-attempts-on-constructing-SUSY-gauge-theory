from fractions import Fraction as Q
from itertools import permutations,product

checks=0
for n,m in product(range(36,124),range(1,8)):
 if n%3:continue
 widths=[1+int(j%3==2) for j in range(m)]
 # Exact fractional empty transfer subdivisions.
 a=(Q(n,2)-sum(widths))/(2*m)
 if a<=0:continue
 times=[2*a+w for w in widths]
 p=[Q(n)/t for t in times]
 assert sum(1/pi for pi in p)==Q(1,2)
 assert all(pi>=2 for pi in p)
 for w,pi in zip(widths,p):
  if w==1: assert 1/pi==2*(a+Q(1,2))/n
  else:assert 1/pi==2*(a+1)/n
  checks+=1
rots=[]
for p in permutations(range(3)):
 ps=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
 for s in product((-1,1),repeat=3):
  if ps*s[0]*s[1]*s[2]==1:
   rots.append(tuple(tuple(s[i] if p[i]==j else 0 for j in range(3)) for i in range(3)))
for a,b,c,d in product(range(3),repeat=4):
 assert sum(Q(R[a][b],len(rots)) for R in rots)==0
 assert sum(Q(R[a][b]*R[c][d],len(rots)) for R in rots)==Q((a==c)*(b==d),3)
 checks+=2
print(f'{checks} sparse thermal-clock and exact adjoint singlet-channel fixture relations')
