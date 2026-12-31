from fractions import Fraction as Q
from itertools import product
def pf(M):
 n=len(M)
 if n==0:return Q(1)
 return sum((-1)**(j+1)*M[0][j]*pf([[M[k][l] for l in range(1,n) if l!=j] for k in range(1,n) if k!=j]) for j in range(1,n))
def mm(A,B):
 return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def mixed(c,s,m):
 C=[[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]]
 D=[[c*c,0,c*s,0],[0,c*c,0,c*s],[-c*s,0,c*c,0],[0,-c*s,0,c*c]]
 Dm=[[m*(i==j)+(1-m)*D[i][j] for j in range(4)] for i in range(4)]
 A=mm(C,Dm)
 assert all(A[i][j]==-A[j][i] for i in range(4) for j in range(4))
 P=pf(A)/pf(C)
 blocks={0:c**4,2:2*c*c*s*s,4:s**4}
 assert sum(m**d*v for d,v in blocks.items())==P**2
 assert P==c*c+m*m*s*s>=0
 return blocks,P
def conv(A,B):
 C={}
 for i,a in A.items():
  for j,b in B.items():C[i+j]=C.get(i+j,0)+a*b
 return C
angles=[(Q(1),Q(0)),(Q(0),Q(1))]+[(Q(1-t*t,1+t*t),Q(2*t,1+t*t)) for t in []]
angles += [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(8,17),Q(15,17))]
mass=[Q(0),Q(1),Q(1,11),Q(2,3),Q(1,100)]
count=0
for m,ang,np,nm in product(mass,product(angles,repeat=3),range(4),range(4)):
 B={0:Q(1)};P=Q(1)
 for c,s in ang:
  b,p=mixed(c,s,m);B=conv(B,b);P*=p
 for j in range(np+nm):
  # Both actual mismatch signs square to one; C=±J, Dm=m I, Pf ratio m
  J=[[0,(-1)**(j%2)],[(-1)**(j%2+1),0]]
  assert pf([[m*x for x in row] for row in J])/pf(J)==m
  B=conv(B,{2:Q(1)}); P*=m
 assert sum(m**d*v for d,v in B.items())==P**2
 if m>0:
  for k in range(max(B)+1):
   assert m**k*sum(v for d,v in B.items() if d<=k)<=P**2
 count+=1
print('PASS',count,'paired block/mismatch mass identities and finite-degree envelopes')
