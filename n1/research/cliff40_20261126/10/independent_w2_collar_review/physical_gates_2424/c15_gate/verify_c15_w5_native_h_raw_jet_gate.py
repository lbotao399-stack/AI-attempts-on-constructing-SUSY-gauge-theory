from dataclasses import dataclass
from fractions import Fraction as F
@dataclass(frozen=True)
class I:
 l:F; u:F
 def __post_init__(self):
  assert self.l<=self.u
 def __add__(self, y):
  y=ify(y); return I(self.l+y.l,self.u+y.u)
 __radd__=__add__
 def __neg__(self): return I(-self.u,-self.l)
 def __sub__(self,y):return self+-ify(y)
 def __rsub__(self,y):return ify(y)+-self
 def __mul__(self,y):
  y=ify(y); v=[a*b for a in (self.l,self.u) for b in (y.l,y.u)]
  return I(min(v),max(v))
 __rmul__=__mul__
 def recip(self):
  if not self.l>0:raise ValueError("positive denominator not certified")
  return I(1/self.u,1/self.l)
def ify(x):
 return x if isinstance(x,I) else I(F(x),F(x))
def box(l,u):return I(F(l),F(u))
def sq(x):
 a,b=x.l**2,x.u**2
 return I(min(a,b) if x.l*x.u>0 else F(0),max(a,b))
def quotient(d,n):
 D,S,T,Q=map(ify,d); N,Y,Z,W=map(ify,n)
 if D.l<=0:return "UNBOUNDED_OR_UNCERTIFIED_DENOM",None
 numerator=sq(D)*W-D*(Y*T+Z*S+N*Q)+2*N*S*T
 ans=numerator*(D*D*D).recip()
 return ("POSITIVE" if ans.l>0 else "NEGATIVE" if ans.u<0 else "INCONCLUSIVE"),ans
def scale_clip(t,s,c,h):
 # pointwise h interval multiplied into the true four raw factors.
 return [h,h*s,h*t,h*(c+s*t)]
def tubes(p,eps):
 s0=t0=box("-.481","-.479"); s1=t1=box(".024",".027")
 c0=box(".0097",".0101"); c1=box("-.0015","-.00001")
 round_trip=box("-2e-9","2e-9")
 s0,t0,s1,t1,c0,c1=(j+round_trip for j in (s0,t0,s1,t1,c0,c1))
 # Input intervals include certified per-atom first/log mixed jets, widened
 # by eps to cover both tiny native perturbation and sufficiently small tubes.
 e=I(-eps,eps)
 r0=scale_clip(t0+e,s0+e,c0+e,ify(1))
 r1=scale_clip(t1+e,s1+e,c1+e,ify(1))
 g0=scale_clip(t0+e,s0+e,c0+e,e)
 g1=scale_clip(t1+e,s1+e,c1+e,1+e)
 w=1-p
 D=[ify(1)]+[w*x+p*y for x,y in zip(r0[1:],r1[1:])]
 N=[w*x+p*y for x,y in zip(g0,g1)]
 return quotient(D,N)
if __name__=='__main__':
 ep0=F(1,10**22)
 # Approx score/contact perturbation is carried as *separate widened*
 # endpoints to avoid treating its error as shifted mark error.
 x=tubes(box("3.574e-16","3.581e-16"),ep0)
 y=tubes(ify(F(1,2)),F(1,10**12))
 assert x[0]=="POSITIVE" and y[0]=="NEGATIVE"
 assert F(85,10**18)<x[1].l<x[1].u<F(91,10**18)
 assert -F(46,10**4)<y[1].l<y[1].u<-F(8,10**4)
 d=[box(0,1),0,0,0]; n=[0,0,0,1]
 assert quotient(d,n)==("UNBOUNDED_OR_UNCERTIFIED_DENOM",None)
 for k in (2,10,100):
  z=quotient([F(1,k),0,0,0],n)
  assert z[1]==ify(k)  # Unsound to regularize generic positive lower bound by assumption
 # Original relative body and nonflat-predictor odds factors
 e=F(1,10**22); delta=600*43**4*21*e
 U=128*delta+2*96*7776*e+96*e
 assert U<F(1,10**8) and 1/(1-U)<1+F(1,10**8)
 qlo=F(1893,100)/(2**48*F(18815,100))*(1-F(1,10**8))
 qhi=F(1896,100)/(2**48*F(18811,100))*(1+F(1,10**8))
 assert F("3.574e-16")<qlo/(1+qlo)<qhi/(1+qhi)<F("3.581e-16")
 print(x[0],float(x[1].l),float(x[1].u),y[0],float(y[1].l),float(y[1].u))

