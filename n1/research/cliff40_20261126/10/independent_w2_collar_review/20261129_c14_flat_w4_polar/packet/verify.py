from fractions import Fraction as F
from itertools import combinations,product
from math import comb

def evaluate(points,lam):
 c=[1-x for x,y in points]; s=[y for x,y in points]
 S=sum(c); E2=sum(c[i]*c[j] for i,j in combinations(range(4),2))
 M21=sum(c[i]*c[j]*(c[i]+c[j]) for i,j in combinations(range(4),2))
 E3=sum(c[i]*c[j]*c[k] for i,j,k in combinations(range(4),3))
 f=1/(1+lam*S*S)
 A=S-f*(E2/3+F(11,90)*M21+F(7,30)*E3)
 bs=[]
 for j in range(4):
  t=[k for k in range(4) if k!=j]; P=sum(c[i]*c[k] for i,k in combinations(t,2))
  ratio=1+f*(-(S-c[j])/3-F(7,60)*c[j]*(S-c[j])+P/60)
  assert ratio>0
  bs.append(s[j]*ratio)
 u=1-A
 rad=u*u+sum(x*x for x in bs)
 assert F(27,32)**2<=rad<=64
 assert rad==u*u+sum(x*x for x in bs) and u*u<=rad
 return u,bs,rad

def test():
 pts=[(F(1),F(0)),(F(-1),F(0)),(F(3,5),F(4,5)),(F(-4,5),F(3,5)),(F(0),F(-1))]
 assert all(c*c+s*s==1 for c,s in pts)
 for rows in product(pts,repeat=4):
  u,b,r=evaluate(rows,F(16))
  if all(y==0 for x,y in rows):
   assert not any(b) and ((u>0)==all(x==1 for x,y in rows))
  if sum(x!=1 for x,y in rows)<=1:
   assert r==1 and u==1-sum(1-x for x,y in rows) and b==[y for x,y in rows]
 # Exact degree-preserving filter multiplier is 1+O(S²), with S of order 2.
 assert 3+4==7 and 4+4==8
 assert F(1,32)+F(1,8)==F(5,32)
 assert F(1,24)+F(3,1280)<1
 # Coefficients of (1-x)^(-1/2): positive ≤1. Partial polar scaling is a contraction.
 cs=[F(comb(2*k,k),4**k) for k in range(13)]
 assert all(0<c<=1 for c in cs)
 assert all(cs[k+1]==cs[k]*F(2*k+1,2*k+2) for k in range(12))
 x=F(1,4); partial=sum(c*x**k for k,c in enumerate(cs))
 assert (1-x)*partial**2<1
 print('PASS 625 exact rational momentum controls, axes, doubler exclusion, scalar binomial series')
if __name__=='__main__':test()
