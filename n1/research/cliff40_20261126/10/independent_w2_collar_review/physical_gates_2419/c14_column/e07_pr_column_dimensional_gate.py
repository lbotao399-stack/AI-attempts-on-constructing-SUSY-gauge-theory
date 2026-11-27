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
