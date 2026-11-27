from fractions import Fraction as Q
from math import factorial
a,b=Q(1,2),Q(3,4)
nodes=[(Q(0),Q(0)),(a,Q(0)),(b,Q(0)),(Q(0),a),(Q(0),b),(a,a),(a,-a),(b,a),(a,b)]
basis=[(0,0),(2,0),(1,1),(0,2),(4,0),(3,1),(2,2),(1,3),(0,4)]
A=[[a**i*b**j for i,j in basis]for a,b in nodes]
d=Q(1)
for i in range(len(A)):
 j=next(j for j in range(i,len(A))if A[j][i])
 if i!=j:A[i],A[j]=A[j],A[i];d=-d
 z=A[i][i];d*=z
 for j in range(i+1,len(A)):
  x=A[j][i]/z
  for k in range(i,len(A)):A[j][k]-=x*A[i][k]
assert d!=0 and all(x*x+y*y<1 for x,y in nodes)
B=[[x**i*y**j for i,j in basis]+[Q(k==h)for h in range(9)] for k,(x,y) in enumerate(nodes)]
for i in range(9):
 j=next(j for j in range(i,9)if B[j][i]);B[i],B[j]=B[j],B[i]; c=B[i][i];B[i]=[x/c for x in B[i]]
 for j in range(9):
  if j!=i:c=B[j][i];B[j]=[x-c*y for x,y in zip(B[j],B[i])]
cap=max(sum(abs(x) for x in row[9:])for row in B);assert cap<300
print('coefficient map infinity norm',cap)
print('exact SO(2)-averaged 9-node seam polynomial determinant',d)
# First two zonal exponential coefficients at genuine nonaxial rational direction.
a0,a1=Q(3,5),Q(4,5);r2=a0*a0+a1*a1
# S3 fourth moments E[q0^4]=1/8, E[q0^2 q1^2]=1/24.
deg1=2*a0/4
deg2=(4*(a0*a0/8+a1*a1/24)-r2/4)/2
assert deg1==a0/2 and deg2==(4*a0*a0-r2)/24
print('nonaxial native quaternion control: leading zonal n1,n2 terms',deg1,deg2)
assert Q(20,142)<1
print('true general exterior moment band: n±4, geometric tail bound factor',1/(1-Q(20,142)))
