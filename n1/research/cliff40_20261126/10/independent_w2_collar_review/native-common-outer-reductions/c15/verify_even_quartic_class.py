from fractions import Fraction as F
from itertools import permutations,product
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def J(w):return ((0,w[2],-w[1]),(-w[2],0,w[0]),(w[1],-w[0],0))
def det2(M):return M[1][1]*M[2][2]-M[1][2]*M[2][1]
def adj(M):
 return tuple(tuple((-1)**(i+j)*(M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3]-M[(j+1)%3][(i+2)%3]*M[(j+2)%3][(i+1)%3])*(-1)**(int(j==1)+int(i==1)) for j in range(3)) for i in range(3))
def det(R):
 return dot(R[0], (R[1][1]*R[2][2]-R[1][2]*R[2][1],R[1][2]*R[2][0]-R[1][0]*R[2][2],R[1][0]*R[2][1]-R[1][1]*R[2][0]))
G=[]
for per,ss in product(permutations(range(3)),product((-1,1),repeat=3)):
 R=tuple(tuple(s*int(x==k) for x in range(3)) for s,k in zip(ss,per))
 if det(R)==1:G.append(R)
assert len(G)==24
u=(2,3,5);v=(7,-2,3);w=(4,-1,0);M=((3,1,-2),(1,2,6),(-2,6,-1))
M=tuple(tuple(M[i][j]+J(w)[i][j] for j in range(3)) for i in range(3))
trace=sum(M[i][i] for i in range(3))
def calc(R):
 n,j,k=R;c=(n[0]+2)**2
 T=tuple(tuple(dot(x,[dot(row,y) for row in M]) for y in (j,k)) for x in (j,k))
 direct=dot(n,u)*dot(n,v)-T[0][0]*T[1][1]+T[0][1]*T[1][0]
 co=adj(M)
 assert direct==dot(n,u)*dot(n,v)-dot(n,[dot(row,n) for row in co])
 return c,direct,dot(n,u),dot(n,v),T
data=list(map(calc,G)); Z=sum(t[0] for t in data)
def avg(f):return F(sum(t[0]*f(*t) for t in data),Z)
r=avg(lambda c,p,u,v,T:p)
U=avg(lambda c,p,u,v,T:u);V=avg(lambda c,p,u,v,T:v)
S=avg(lambda c,p,u,v,T:(T[0][0]+T[1][1]))/2
W=avg(lambda c,p,u,v,T:(T[0][1]-T[1][0]))/2
for i,k in product(range(2),repeat=2):
 assert avg(lambda c,p,u,v,T:T[i][k])==((S,W),(-W,S))[i][k]
assert S*S+W*W==det2(((0,0,0),(0,S,W),(0,-W,S)))
print('PASS actual spin/color Pf signs and exact axial conditional algebra, rational orientation fixture',r-U*V+S*S+W*W)
# Algebra control for outer covariance: two conditional blocks M=sI at s=0,2.
# Inner G4=0, but E[-s²]+(E s)²=-1.
X=(F(0),F(2)); assert -sum(x*x for x in X)/2+(sum(X)/2)**2==-1
# Delta scalar=0 and U=V=0, W=±1 is another negative outer term.
W=(-1,1); assert -sum(x*x for x in W)/2+(F(sum(W),2))**2==-1
print('PASS inner G4 = 0 does not imply integrated G4 = 0; no native parameter value inferred from fixture')
from math import factorial
zlo,zhi,eta=F(690,1000),F(694,1000),F(1,10**5)
def upper(n):return (F(103,100)*(zhi/2)**n/F(factorial(n)))**2*n*n/3
# Consecutive n ratio <= (z/2)^2/n². Sum over all n>=3 is conservative.
assert (zhi/2)**2/9<F(1,70)
assert (zlo/2)**2*(1-eta*eta/2)**2/3-upper(3)/(1-F(1,70))>F(39,1000)
print('PASS native class first directional moment / r > .039 / D(r) for all r>0')
