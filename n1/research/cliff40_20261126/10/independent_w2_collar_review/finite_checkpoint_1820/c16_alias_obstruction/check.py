from fractions import Fraction as F
from pathlib import Path
from math import isqrt,prod
import hashlib,struct
r=Path('/tmp/ward-heavy-anchor-pins.kwAtUx/fields/810019.f64').read_bytes()
assert hashlib.sha256(r).hexdigest()=='b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733'
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def hol(x,after):
 p=(F(1),F(0),F(0),F(0)); norm=F(1);t,a,b,c=x
 for j in range(6):
    site=((t*6+(a+j)%6)*6+b)*6+c
    q=tuple(map(F,struct.unpack_from('<4d',r,32*(4*site+1))))
    if after and site==0:q=(F(1),F(0),F(0),F(0))
    p=mul(p,q);norm*=sum(v*v for v in q)
 n=10**24;m=isqrt(norm.numerator*n*n//norm.denominator)
 return tuple(sorted((p[0]/F(m,n),p[0]/F(m+1,n))))
for after in (False,True):
 for b,c in ((3,0),(0,3)):
    x,y=hol((0,3,b,c),after),hol((1,3,b,c),after)
    assert x[1]<y[0] or y[1]<x[0]
    print('after',after,'coarse spatial',(1,b//3,c//3),'base/next-time trace',tuple(map(float,x)),tuple(map(float,y)))
# New threshold even optimistically taking covered upper a=0:
# p>(B-1)/B; B=I e^32, and both I>.16, e>2.7.
assert F(16,100)*F(27,10)**32 > 10**13
print('PASS opposite same-root winding traces, worst complement requires coverage > 1-1e-13 even if covered odds 0')
