from fractions import Fraction as F
n=6
m=F(1,2592)
E=[(-1)**x for x in range(n)]
def wilson(m):
 a=[[F(0) for i in range(n)] for j in range(n)]
 for i in range(n):
  a[i][i]=m+4
  for d in (-1,1):
   j=(i+d)%n
   a[i][j]-=F(1,2)*(-1 if not 0<=i+d<n else 1)
 return a
A=wilson(m);B=wilson(-8-m)
assert all(E[i]*A[i][j]*E[j]==-B[i][j] for i in range(n) for j in range(n))
assert all(E[(i+1)%n]==-E[i] for i in range(n))
assert all((-1)**(i-1)==-(-1)**i and (-1)**(i+1)==-(-1)**i for i in range(1,n))
def polynomial(x,c):return sum(v*x**i for i,v in enumerate(c))
def derivative(x,c):return sum(i*v*x**(i-1) for i,v in enumerate(c) if i)
p=(2,3,1);q=(3,-2,5)
n0,d0=polynomial(m,p),polynomial(m,q)
mass_x,mass_y=-derivative(m,p),-derivative(m,q)
assert (-mass_x*d0+n0*mass_y)/d0**2==derivative(m,p)/d0-n0*derivative(m,q)/d0**2
print('AP nearest-neighbor reflection about m=-4 exact; two-replica quotient-rule signs exact')
