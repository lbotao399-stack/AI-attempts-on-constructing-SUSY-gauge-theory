from fractions import Fraction as F
from itertools import product

def m(*e): return {e:F(1)}
def scale(a,c):return {p:v*c for p,v in a.items()}
def add(*args):
 out={}
 for a in args:
  for p,v in a.items():out[p]=out.get(p,0)+v
 return {p:v for p,v in out.items() if v}
def mul(a,b):
 out={}
 for p,v in a.items():
  for q,w in b.items():
   k=tuple(x+y for x,y in zip(p,q));out[k]=out.get(k,0)+v*w
 return {p:v for p,v in out.items() if v}
def test():
 x,y,z=m(1,0,0),m(0,1,0),m(0,0,1)
 squares=[mul(a,a) for a in (x,y,z)]
 p=add(*squares);pp=mul(p,p)
 s4=add(*(mul(a,a) for a in squares))
 p4=add(scale(s4,F(1,360)),scale(add(*(mul(squares[i],squares[j]) for i,j in ((0,1),(0,2),(1,2)))),F(1,144)))
 a=scale(add(pp,scale(s4,-4)),F(1,720))
 ax=scale(mul(x,add(p,scale(squares[0],-4))),F(1,720))
 b5=add(mul(x, add(scale(pp,F(1,144)),scale(p4,-1),scale(a,-2))),mul(p,ax))
 assert b5[(1,2,2)]==F(1,240)
 assert b5[(5,0,0)]==F(1,120) and b5[(3,2,0)]==F(-1,720) and b5[(1,4,0)]==F(1,72)
 # Signed/averaged AP stencil finite-difference functional on Taylor monomials.
 def op(e):
  a,b,c=e
  return F(0) if not a%2 or b==0 or c==0 or b%2 or c%2 else F(2**(b+c))
 assert sum(op(e)*v for e,v in b5.items())==F(1,15)
 for displacement in product(range(-2,3),repeat=4):
  if sum(map(abs,displacement))<=2:
   assert not all(displacement[j] for j in range(3))
 R=F(1,2**26); t=F(1,2**96)
 assert 12*t*t/R**7/(1-(t/R)**2)<F(1,15)
 print('PASS exact W4 degree-five Taylor arithmetic and finite AP stencil annihilator')
if __name__=='__main__':test()
