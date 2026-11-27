from fractions import Fraction as F
class I:
 def __init__(self,a,b=None):self.a=F(a);self.b=F(a if b is None else b)
 def __add__(x,y):
  if not isinstance(y,I):y=I(y)
  return I(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return I(-x.b,-x.a)
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if not isinstance(y,I):y=I(y)
  z=[a*b for a in (x.a,x.b) for b in (y.a,y.b)]
  return I(min(z),max(z))
 __rmul__=__mul__
 def __truediv__(x,y):return x*(1/F(y))
 def __bool__(x):return x.a!=0 or x.b!=0
def coord(x):
 if not isinstance(x,I):x=I(x)
 a=lambda u:(1-u*u)/(1+u*u)
 b=lambda u:2*u/(1+u*u)
 return I(a(x.b),a(x.a)),I(b(x.a),b(x.b))
