from fractions import Fraction as F
from itertools import product

def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def bar(x):return x[0],-x[1],-x[2],-x[3]
def scale(c,x):return tuple(c*y for y in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
basis=[tuple(F(i==j,2) for i in range(4)) for j in (1,2,3)]
def deriv(a,W,left,right):
 A=basis[a]; x=(F(0),)*4
 if left:x=add(x,mul(A,W))
 if right:x=add(x,scale(-1,mul(W,A)))
 return x
def g(a,x):
 den=1+x*x
 return tuple((1-x*x)/den if j==0 else 2*x/den if j==a else F(0) for j in range(4))
count=0
for i,j,k in product(range(1,4),repeat=3):
 U=[g(i,F(1,5)),g(j,F(2,3)),g(k,F(2,5)),g(i,F(4,5)),g(k,F(1,3))]
 W=[mul(U[t+1],bar(U[t])) for t in range(4)]
 # The two endpoint charges + a fully conjugated internal step.
 for a,b in product(range(3),repeat=2):
    dm=deriv(a,W[0],True,False)
    dp=deriv(a,W[3],False,True)
    assert dm[0]+dp[0]==-(W[0][a+1]-W[3][a+1])/2
    assert deriv(a,W[1],True,True)[0]==0
    sym=(dm[b+1]-dp[b+1]+deriv(b,W[0],True,False)[a+1]-deriv(b,W[3],False,True)[a+1])/2
    assert sym==(W[0][0]+W[3][0])*(a==b)/2
    # Ordered second category: other interval rotates, left-multiplies,
    # right-multiplies, or misses each of these endpoint steps.
    li,ri=(True,False); lj,rj=(bool(a%2),bool(b%2))
    e_first=W[0][a+1]
    dj_e=deriv(b,W[0],lj,rj)[a+1]
    q_second=deriv(a,deriv(b,W[0],lj,rj),li,ri)[0]
    assert q_second==-dj_e/2
    beta=F(9,2)
    dj_q=deriv(b,W[0],lj,rj)[0]
    e_second=-2*dj_q
    direct=beta*q_second+beta**2*dm[0]*dj_q
    assert direct==beta**2/4*e_first*e_second-beta/2*dj_e
    count+=5
    def eps(a,b,c):
     return 0 if len({a,b,c})<3 else (-1)**sum(u>v for f,u in enumerate((a,b,c)) for v in (a,b,c)[f+1:])
    for d in range(3):
      assert sum(eps(aa,bb,d)*deriv(bb,W[0],lj,rj)[aa+1] for aa,bb in product(range(3),repeat=2)) == (lj+rj)*W[0][d+1]
      count+=1
print(f'{count} exact oriented arc-generator, endpoint Hessian and ordered-contact checks')
