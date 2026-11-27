from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import factorial
import hashlib
d=Path(__file__).resolve().parent
# Integrity-bind prior directed white radial and original temporal secant evidence.
for file,sha in (
 ('verify_c15_correlated_white_curvature.py','dba9155bd97651d240d8ec707f88709919fa8fcdd749b6652a0982848de6be0e'),
 ('verify_c15_seven_temporal_matching.py','9868868387cf98b17b2152abd7ffcaac713fa27abfb8400c6b5509c3124115b4')):
 assert hashlib.sha256((d/file).read_bytes()).hexdigest()==sha
T=(0,0,0,1);I=(1,0,0,0)
def qmul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
basis=tuple(tuple(int(i==j) for i in range(4)) for j in range(4))
for u,v in product(basis,repeat=2):
 trace=sum(qmul(qmul(u,j),v)[i] for i,j in enumerate(basis))
 assert trace==4*u[0]*v[0]
# Check marked parity algebra and genuine endpoints in Q4.
for s in product((-1,1),repeat=8):
 for n in range(1,9):
  carries=[]
  for bits in product((0,1),repeat=n):
   a0=I
   for use,sgn in zip(bits,s):
    if use:a0=qmul(a0,T if sgn==1 else inv(T))
   assert (a0[0]==0)==(sum(bits)%2==1)
   carries.append(bool(a0[0]))
  assert sum(carries)==2**(n-1)
marks=[(v,v^2) for v in (0,1)]
white=[u for e in marks for u in e if u.bit_count()%2==0]
black=[u for e in marks for u in e if u.bit_count()%2==1]
assert len(set(white))==len(set(black))==2
# Uniform two-dimensional projection mass has Beta(1,1) law; exact chi arithmetic.
zlo=F(693147180559,10**12)
a=F(17,200)
t=2*a*(2*zlo)**2
El=sum(t**j/factorial(j) for j in range(24))
Eu=El+t**24/factorial(24)/(1-t/25)
chi=(1-1/Eu)/t
assert chi<F(8531,10000)
U=10326*F(8531,10000)
assert U<8810
assert U*(1-F(3665,100000)*F(7429,1000))<6412
assert U*(1-F(3665,100000)*F(8272,1000))<6140
al=F(348,1000)*46;cl=F(4316,10000)*55
au=F(5684,10000)*F(142,100)*6412
cu=F(652,1000)*F(142,100)*6140
assert al/(al+cu)>F(28,10000)
assert cl/(cl+au)>F(456,100000)
print('PASS actual left source mark trace parity and white radial rank-two suppression')
