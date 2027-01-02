from fractions import Fraction as F
from itertools import product
from math import exp,log
n=0
# Exact products: small defect full difference, no absorbing into isometry.
def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def add(A,B):return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def neg(A):return [[-v for v in r] for r in A]
def sub(A,B):return add(A,neg(B))
I=[[1,0],[0,1]]
M0=[[F(3,5),0],[0,F(3,5)]]
N0=[[F(4,5),0],[0,F(4,5)]]
for a in product(range(-1,2),repeat=4):
 for b in product(range(-1,2),repeat=4):
  M=add(M0,[[F(a[0],10),F(a[1],10)],[F(a[2],10),F(a[3],10)]])
  N=add(N0,[[F(b[0],10),F(b[1],10)],[F(b[2],10),F(b[3],10)]])
  d=sub(I,add(mul(tr(M),M),mul(tr(N),N)))
  d1=neg(add(add(mul(tr(sub(M,M0)),M),mul(tr(M0),sub(M,M0))),
             add(mul(tr(sub(N,N0)),N),mul(tr(N0),sub(N,N0)))))
  assert d==d1;n+=1
# True rounded physical R scales; omitted mixed lift z uses fine 2L.
for L in [3,5,11]:
 for r in [10**6,10**7,10**8]:
  R=r//100000
  for rho in range(-(L-1)//2,(L-1)//2+1):
   for eps in [0,1]:
    for z in range(-R//(2*L)-4,R//(2*L)+5):
     if abs(2*(L*z-rho)-eps)>R:
      assert 2*L*abs(z)>R-(L-1)-1
     n+=1
print('PASS:',n,'exact defect and physical tail support diagnostics')
# Exponent sanity only: analytic delay is the argument in README.
for u in [100,200,400,800,1600]:
 print(u, 'log delay ratio components', [round(8*log(u)-u,4),round(12*log(u)-.48*u,4),round(8*log(u)-.01*u*u+.5*u,4),round(10*log(u)-.49*u,4)])
