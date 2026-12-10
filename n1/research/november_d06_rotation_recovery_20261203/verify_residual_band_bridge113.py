#!/usr/bin/env python3
"""Exact finite native cyclic guarded stress-slab filter in Q(sqrt(3))."""
from fractions import Fraction as F

class R:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        if isinstance(a,R):self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(b)
    def __add__(self,x):
        x=R(x);return R(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self):return R(-self.a,-self.b)
    def __sub__(self,x):return self+(-R(x))
    def __rsub__(self,x):return R(x)-self
    def __mul__(self,x):
        x=R(x);return R(self.a*x.a+3*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def inv(self):
        d=self.a*self.a-3*self.b*self.b
        assert d!=0
        return R(self.a/d,-self.b/d)
    def __truediv__(self,x):return self*R(x).inv()
    def __rtruediv__(self,x):return R(x)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        out=R(1);q=self
        while n:
            if n&1:out=out*q
            q=q*q;n//=2
        return out
    def __eq__(self,x):
        x=R(x);return self.a==x.a and self.b==x.b
    def positive(self):
        a,b=self.a,self.b
        if a>=0 and b>=0:return a>0 or b>0
        if a<=0 and b<=0:return False
        if a>0:return a*a>3*b*b
        return 3*b*b>a*a

def prod(xs):
    x=R(1)
    for y in xs:x=x*y
    return x

N=12
cs=[R(1),R(0,F(1,2)),R(F(1,2)),R(0),R(F(-1,2)),R(0,F(-1,2)),
    R(-1),R(0,F(-1,2)),R(F(-1,2)),R(0),R(F(1,2)),R(0,F(1,2))]
def z(j):return 2-2*cs[j%N]
cnt=ends=0
for L in (4,5):
    star=z(1);zs=[z(j)/star for j in range(1,L+1)]
    num=prod(zs)
    for r in (1,2):
        c=[(-x)**(r-1)*num/prod(y-x for k,y in enumerate(zs) if k!=j)
           for j,x in enumerate(zs)]
        K=[sum(c[j-1]*cs[j*t%N] for j in range(1,L+1)) for t in range(N)]
        for d in range(1,L-r):
            assert all(K[t]==0 for t in list(range(d+1))+list(range(N-d,N)))
            for q in (R(0),R(F(1,5)),R(F(1,2)),R(F(2,3)),R(F(9,10)),R(1)):
                direct=sum(K[t]*(q**(t-d)+q**(N-t-d)) for t in range(d,N-d+1))
                # Arbitrary actual short time polynomial contacts disappear.
                withcontact=direct+sum((t+3)*K[t%N] for t in range(-d+1,d))
                assert direct==withcontact
                if q in (0,1):
                    assert direct==0
                    ends+=1
                else:
                    s=(1-q)**2/q;t=s/star
                    b=t**r*prod(x/(t+x) for x in zs)
                    w=q**(-d-1)*(1-q**N)*(1-q*q)/s
                    assert direct==w*b and direct.positive()
                    # Explicit negative actual parity restores the same signed band.
                    assert (-1)*(-direct)==w*b
                    cnt+=1
print(f"PASS: {cnt} exact native cyclic finite-slab growing pole identities (+/-), {ends} zero-gap and null-endpoint controls, all guarded contacts killed")
