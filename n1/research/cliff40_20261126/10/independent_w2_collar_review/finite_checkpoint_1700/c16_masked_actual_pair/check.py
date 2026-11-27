import struct,hashlib
from fractions import Fraction as F
from pathlib import Path
from math import prod,isqrt
p=Path('/tmp/ward-heavy-anchor-pins.kwAtUx/fields/810019.f64')
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733'
def q(x,j):return tuple(map(F,struct.unpack_from('<4d',raw,32*(4*x+j))))
def mu(p,q):
 a,b,c,d=p;e,f,g,h=q
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def conj(x):return x[0],-x[1],-x[2],-x[3]
def square(x):return sum(z*z for z in x)
def sqrtbounds(x,n=10**24):
 m=isqrt(x.numerator*n*n//x.denominator)
 return F(m,n),F(m+1,n)
def tau(q0):
 qs=[q0,q(36,2),conj(q(6,1)),conj(q(0,2))]
 num=mu(mu(mu(*qs[:2]),qs[2]),qs[3])[0]
 lo,hi=sqrtbounds(prod(square(u) for u in qs))
 return tuple(sorted((num/lo,num/hi)))
old=tau(q(0,1));new=tau((F(1),F(0),F(0),F(0)))
cut=F(1,512*(43**4)**2)
assert all(2-2*r[1]>cut*cut for r in (old,new))
pdelta=(old[0]-new[1],old[1]-new[0])
assert pdelta[0]*pdelta[1]>0
print('exact original via word scalar intervals',list(map(float,old)),list(map(float,new)))
print('usesMin mask both false; Wilson local price new-old interval',list(map(float,pdelta)))
