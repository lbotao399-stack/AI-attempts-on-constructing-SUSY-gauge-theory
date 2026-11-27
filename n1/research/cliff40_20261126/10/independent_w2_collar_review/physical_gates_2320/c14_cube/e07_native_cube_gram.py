from itertools import product
from fractions import Fraction as Q
from math import isqrt
sites=list(product(range(2),repeat=3)); E=[]
for x in sites:
 for a in range(3):
  if x[a]==0:E.append((x,a))
ei={x:i for i,x in enumerate(E)}
def sh(x,a): z=list(x);z[a]+=1;return tuple(z)
fs=[]
for d,s in product(range(3),range(2)):
 x=tuple(s if i==d else 0 for i in range(3));a,b=[i for i in range(3)if i!=d]
 fs.append(sum(1<<ei[y] for y in ((x,a),(sh(x,a),b),(sh(x,b),a),(x,b))))
def xx(a):
 s=0
 for v in a:s^=v
 return s
ss={xx(fs[j] for j in range(6)if f>>j&1) for f in range(64)}
assert len(E)==12 and len(ss)==32 and xx(fs)==0 and sum(x==0 for x in ss)==1
assert sorted(bin(y).count('1') for y in ss).count(4)==6
sig={tuple((-1)**bin(z&f).count('1') for f in fs) for z in range(2**12)}
assert len(sig)==32 and all(xx(1 if w<0 else 0 for w in s)==0 for s in sig)
assert [sum(sum(w<0 for w in s)==i for s in sig)for i in range(7)]==[1,0,15,0,15,0,1]
# Outward-loop Gram consists of Walsh transform of the exact positive cube weights.
# The local normalized center K is diag(t^popcount) in these same irreps.
a=Q('0.00000011253517471925'); b=Q('0.00000011253517471927')
z=Q(1);p=Q(1)
for j in range(1,161):p*=Q(16,j);z+=p
assert a<1/(z+p*Q(16,161)/(1-Q(16,162)))<=1/z<b
t=(1-b)/(1+b)
d=3*b*b+3*(1-t**12)
assert d<Q('0.0000082')
# ||F-P_identity||_HS <= sqrt(32)*d <= 6d; both norms at most 1+6d.
eta0=(Q(1,32)-12*d-36*d*d)/(1+12*d+36*d*d)
eta1=(Q(1,32)+12*d+36*d*d)/(1-12*d-36*d*d)
assert Q('.0311')<eta0<=eta1<Q('.0314')
print('native cube face parity basis',len(ss),'local configurations by count',[1,0,15,0,15,0,1])
print('cube-local center-only ||F-P_I|| bound',float(d),'eta0 certified',float(eta0),float(eta1))
print('odd plaquette center fiber relative temporal multiplier lower',float(t**4))
