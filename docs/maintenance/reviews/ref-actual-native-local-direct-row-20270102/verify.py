from fractions import Fraction as F
from itertools import product
# periodic AP double-cover cocycle and projection moment test
n=0
for N in range(2,8):
 for a,r,z in product(range(N),range(-12,13),range(-12,13)):
  wind=lambda x,t: F((-1)**((x+t)//N))
  # negative powers of -1 in Python produce exact ±1 floats representable
  assert wind(a,r)*wind((a+r)%N,z)==wind(a,r+z)
  n+=1
# weighted two wing total pair bound on finite coordinates, signed coefficients
m=0
for vals in product(range(-2,3),repeat=6):
 A=[[vals[0],vals[1]],[vals[2],vals[3]]]
 K=[[0,vals[4]],[-vals[4],vals[5]]]
 d=lambda i,j:(1+abs(i-j))**2
 out=[[sum(A[r][i]*K[r][s]*A[s][j] for r,s in product(range(2),repeat=2)) for j in range(2)] for i in range(2)]
 norm=lambda Q:sum(d(i,j)*abs(Q[i][j]) for i,j in product(range(2),repeat=2))
 M=max(sum(d(i,j)*abs(A[i][j]) for j in range(2)) for i in range(2))
 assert norm(out)<=4*norm(K)*M*M
 m+=1
print("PASS AP cocycle",n,"weighted total matrix cases",m)
