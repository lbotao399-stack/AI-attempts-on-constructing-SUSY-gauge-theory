from fractions import Fraction as Q
from itertools import product
def T(a):return tuple(zip(*a))
def mul(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in T(b)) for r in a)
S=((0,1,0,0),(-1,0,0,0),(0,0,0,1),(0,0,-1,0))
checks=0
for s,t,r in product((Q(5,4),Q(3,2),Q(2)),(Q(0),Q(1,8),Q(1,4),Q(4,5),Q(5,4),Q(3,2)),(Q(0),Q(1,4),Q(1,2),Q(1))):
 a=((0,s,r,0),(-s,0,0,r),(-r,0,0,t),(0,-r,-t,0))
 a0=((0,s,0,0),(-s,0,0,0),(0,0,0,t),(0,0,-t,0))
 assert mul(mul(S,a),T(S))==a
 pf=a[0][1]*a[2][3]-a[0][2]*a[1][3]+a[0][3]*a[1][2]
 sl=t-r*r/s
 assert s*sl==pf
 if t>1: assert sl>0 and pf>0
 c=((0,-t,r,0),(t,0,0,r),(-r,0,0,-s),(0,-r,s,0))
 assert mul(c,a)==tuple(tuple(pf*(i==j) for j in range(4)) for i in range(4))
 basis=tuple(tuple(Q(i==j) for i in range(4)) for j in range(4))
 for i,j in product(range(4),repeat=2):
  def eff(z):
   u0,u1,l0,l1=z
   return (l0-r*u1/s,l1+r*u0/s)
  u,v=basis[i],basis[j]; x,y=eff(u),eff(v)
  fast=(u[1]*v[0]-u[0]*v[1])/s
  slow=x[1]*y[0]-x[0]*y[1]
  assert c[i][j]==s*(sl*fast+slow)
  checks+=1
for beta,k in product(range(8,16),range(1,30)):
 r=1-Q(2,beta)
 q=1-Q(1,beta)
 assert r**(2*k)+r**(-2*k)>2
 if k>=beta: assert q**(2*k)*(r**(2*k)+r**(-2*k))/2>1
 checks+=1
print(f'{checks} exact temporal Schur source/reality and Fock amplified odd-pin checks')
