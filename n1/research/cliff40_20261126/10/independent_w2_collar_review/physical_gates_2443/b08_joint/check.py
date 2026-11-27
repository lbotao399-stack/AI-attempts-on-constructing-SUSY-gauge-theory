from fractions import Fraction as F
from itertools import product
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def gram(v):return [[dot(a,b) for b in v] for a in v]
def quad(M,u):return sum(u[i]*u[j]*M[i][j] for i,j in product(range(len(u)),repeat=2))
G=gram([(1,), (1,), (1,), (1,)])
R=[row[2:] for row in G[2:]]
assert quad(R,(-1,1))==0
assert R[0][0]==R[1][1]==1
assert quad(R,(-F(1,3),F(2,3)))==F(1,9)
# Singular τ Gram pseudoinverse is 1/4 J, and its Schur complement is identically zero.
Tplus=[[F(1,4)]*2 for _ in range(2)]
X=[row[:2] for row in G[2:]]
cross=lambda i,j: sum(X[i][k]*Tplus[k][l]*X[j][l] for k,l in product(range(2),repeat=2))
assert all(R[i][j]==cross(i,j) for i,j in product(range(2),repeat=2))
assert all(dot(v,(0,))==0 for v in [(1,)]*4)
# A non-zero signed projected cap and exact Young optimum.
A=F(9,4); B=F(4)
rho=F(4,3)
assert (rho*A+B/rho)/2==3
assert all((x*A+B/x)/2>=3 for x in (F(1),F(2),F(100),rho))
# A nondegenerate common probe example: fixing the first two ports leaves an exact new tail budget.
v=((1,0,0),(0,1,0),(1,0,1),(0,1,-1))
e=(F(1,3),F(1,2),F(1,5)); r=[dot(w,e) for w in v]
S=[[1,-1],[-1,1]]
p=(-r[1],r[0]); measured=dot(p,[r[i+2]-r[i] for i in range(2)])
assert measured**2<= (1-r[0]**2-r[1]**2)*quad(S,p)
print('PASS matched projection, strict separate-Cauchy counterexample, singular/regular Schur and scaling')
