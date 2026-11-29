from fractions import Fraction as F
from itertools import combinations
from prior import m,scale,add,mul

def cut(a,d=5): return {p:v for p,v in a.items() if sum(p)<=d}
def check():
 xs=[m(*(int(i==j) for i in range(4))) for j in range(4)]
 squares=[mul(x,x) for x in xs]
 s4=add(*(mul(q,q) for q in squares))
 P=add(*squares); PP=mul(P,P)
 f4=add(scale(s4,F(1,360)),scale(add(*(mul(squares[u],squares[v]) for u,v in combinations(range(4),2))),F(1,144)))
 dotA=scale(add(PP,scale(s4,-4)),F(1,720))
 for j in range(4):
  def sin(j,k=1):return add(*(scale(m(*(d if i==j else 0 for i in range(4))),F(c*k**d,den)) for d,c,den in ((1,1,1),(3,-1,6),(5,1,120))))
  def one_minus_cos(j):return add(scale(squares[j],F(1,2)),scale(mul(squares[j],squares[j]),F(-1,24)))
  x=xs[j]; y=[i for i in range(4) if i!=j]
  a=scale(mul(x,add(P,scale(squares[j],-4))),F(1,720))
  target=add(x,scale(mul(x,P),F(-1,6)),mul(x,add(scale(PP,F(1,144)),scale(f4,-1),scale(dotA,-2))),mul(P,a))
  pair=add(*(one_minus_cos(k) for k in y))
  triple=add(*(mul(one_minus_cos(k),one_minus_cos(l)) for k,l in combinations(y,2)))
  basis1=scale(mul(sin(j),pair),F(-1,3))
  basis2=scale(mul(add(sin(j,2),scale(sin(j),-2)),pair),F(7,120))
  basis3=scale(mul(sin(j),triple),F(1,60))
  assert target==cut(add(sin(j),basis1,basis2,basis3))
  assert cut(basis2,4)==cut(basis3,4)=={}
  assert all(sum(e>0 for e in p)==3 and c==F(1,240) for p,c in cut(basis3).items())
  assert cut(add(target,scale(cut(add(sin(j),basis1,basis3)),-1)))==cut(basis2)
 print('PASS all four vector components, exact rational range-three repairs and residual')
if __name__=='__main__':check()
