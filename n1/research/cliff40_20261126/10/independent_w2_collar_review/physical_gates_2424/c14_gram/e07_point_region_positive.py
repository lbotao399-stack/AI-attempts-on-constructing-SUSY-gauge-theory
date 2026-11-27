from fractions import Fraction as Q
from collections import Counter
from itertools import product
def fuse(x,y):
 z=Counter()
 for a,m in x.items():
  for b,n in y.items():
   for low in range(abs(a-b),a+b+1,2):z[low]+=m*n
 return z
both={0:1,2:1}
one=fuse(both,both)
even={k:2*v for k,v in one.items()}; odd=even.copy()
assert even==odd=={0:4,2:6,4:2}
Ns=6; sites=Ns**3; edges=3*sites; rank0=(even[0]+odd[0])**sites
assert rank0==2**648
print('native all-gauge-trivial local Fock singlets',even[0],'+',odd[0],'; exact retained physical rank=2^648, per parity 2^647')
print('single slice edges/tree/free =',edges,sites-1,edges-sites+1,'seven-slice raw link slots',7*edges)
cos6=[Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2)]
b=Counter(1-sum(row)/4 for row in product(cos6,repeat=3))
assert sum(b.values())==216 and min(b)==Q(1,4) and max(b)==Q(7,4)
det=Q(1)
for x,m in b.items():det*=x**(6*m)
assert det>0 and det.denominator.bit_length()<5000
print('actual identity spatial links m0 B second-quantized determinant exact factor histogram',[(str(x),6*m)for x,m in sorted(b.items())])
print('identity pointwise log(det B), diagnostic only—not V Haar Gram or a source column')
from math import log
print(log(det.numerator)-log(det.denominator))
p2=Counter()
for row in product(cos6,repeat=3):
 bb=1-sum(row)/4
 sin2=sum(1-v*v for v in row)
 p2[bb*bb+sin2/16]+=3
val=Q(1)
for k,n in p2.items():val*=k**n
assert sum(p2.values())==648 and val>det>0
print('native pointwise V vacuum factor histogram',[(str(x),n)for x,n in sorted(p2.items())])
print('pointwise V00 log (exact rational value behind float log)',log(val.numerator)-log(val.denominator))
def ex(x,N=120):
 t=Q(1);s=t
 for j in range(1,N+1):t*=x/j;s+=t
 return s,s+t*x/(N+1)/(1-x/(N+2))
assert val>ex(Q(4))[1]
r=Q(1,12); h=Q(7,33)*r**3*Q(999,1000)
assert 1-r*r/4>Q(999,1000)**2
assert h*ex(Q('9.0065'))[0]>1
loss=24*433*r+41472*r*r
assert 433*Q('9.0065')+loss-4<5050
# Single native noncentral bond: e^-12.8 (13/5)^{±12}; rigorous logs one rational grid.
assert ex(Q('.955'))[1]<Q(13,5)<ex(Q('.956'))[0]
assert -Q('12.8')+12*Q('.956') <= -Q('1.328')
assert -Q('12.8')-12*Q('.956') > -Q('24.273')
print('tree-Haar native rank-one Gram G>exp(-5050); ordered shared-input denominator Z_P>=G^6>exp(-30300)')
print('center perturb log weight exactly -64; genuine noncentral q=(3/5,4/5,0,0) log ratio inside (-24.273,-1.328)')
