from fractions import Fraction as F
from math import isqrt
from itertools import product
P=10**18
class I:
 def __init__(s,a,b=None):s.a=F(a);s.b=F(a if b is None else b)
 def __add__(s,t):
  t=asI(t);return I(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return I(-s.b,-s.a)
 def __sub__(s,t):return s+-asI(t)
 def __rsub__(s,t):return asI(t)+-s
 def __mul__(s,t):
  t=asI(t);v=[s.a*t.a,s.a*t.b,s.b*t.a,s.b*t.b];return I(min(v),max(v))
 __rmul__=__mul__
 def __truediv__(s,t):
  t=asI(t);assert t.a>0 or t.b<0;return s*I(1/t.b,1/t.a)
 def __rtruediv__(s,t):return asI(t)/s
 def sq(s):return I(0 if s.a<=0<=s.b else min(s.a*s.a,s.b*s.b),max(s.a*s.a,s.b*s.b))
 def sqrt(s):
  assert s.a>=0
  a=isqrt((s.a.numerator*P**2)//s.a.denominator)
  b=isqrt((s.b.numerator*P**2)//s.b.denominator)+1
  return I(F(a,P),F(b,P))
def asI(t):return t if isinstance(t,I) else I(t)
SQ=I(2).sqrt()/2
sin=[I(0),SQ,I(1),SQ,I(0),-SQ,I(-1),-SQ];cos=sin[2:]+sin[:2]
ph=[(I(1),I(0)),(I(0),I(-1)),(I(-1),I(0)),(I(0),I(1))]
pts=list(product(range(4),repeat=4));V=256
def calc(h):
 Cr=I(0);Ci=I(0);Tr=I(0);Ti=I(0)
 for idx in pts:
  q=[(2*x+y)%8 for x,y in zip(idx,h)]
  c=[(1+cos[t])/2 for t in q];s=[(1-cos[t])/2 for t in q]
  la=4*sum(s)
  num=4*((c[0]+c[1])*(c[2]*s[2]+c[3]*s[3])+(c[2]+c[3])*(c[0]*s[0]+c[1]*s[1]))
  coef=I(0) if la.a==la.b==0 else num/la
  a,b=ph[q[3]%4];Cr+=a*coef/V;Ci+=b*coef/V
  p=[(x+1)%8 for x in q];f=[sin[t] for t in p]
  B=3-sum(cos[t]for t in p);R=(B.sq()+sum(t.sq() for t in f)).sqrt();den=R+B
  assert den.a>0
  a,b=ph[p[3]%4];Tr+=b*f[3]/den/V;Ti-=a*f[3]/den/V
 return Cr,Ci,Tr,Ti
C0,C0i,P0,P0i=calc((0,0,0,0))
Kstar=6*(C0*P0-C0i*P0i)+8*P0/V
assert C0.a==C0.b==F(-9,160)
assert F('-0.038004229300091')<P0.a<P0.b<F('-0.038004229300090')
for h in [(1,1,1,0),(0,0,0,1)]:
 C,Ci,T,Ti=calc(h)
 diff=2*(C0*P0-C0i*P0i)+4*(C*T+Ci*Ti)-Kstar
 if h==(1,1,1,0):assert diff.a>F('0.00215420153278547')
 else:assert diff.b<F('-0.00736331942689260')

