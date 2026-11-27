from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import factorial
import json
a=F(81,100); assert 8*sum(a**(4*t) for t in range(6))>F(13)
sites=list(product(range(6),repeat=3))
faces=[(x,i,j) for x in sites for i,j in ((0,1),(0,2),(1,2))]
sel=[(x,i,j) for x,i,j in faces if (i==0 and x[0]<5) or (i==1 and x[0]==0 and x[1]<5)]
assert len(sel)==390 and Counter(i for x,i,j in sel)=={0:360,1:30}
def step(x,i):
 y=list(x);y[i]=(y[i]+1)%6;return tuple(y)
def edges(x,i,j):
 return [(x,i),(step(x,i),j),(step(x,j),i),(x,j)]
assert max(Counter(k for p in sel for k in edges(*p)).values())>1
b=F(13); z=b/2; M=z
for j in range(1,65):
 z*=b*b/F(4*j*(j+1)); M+=z
M*=2/b
a,b=0,2500
v=M**390
while b-a>1:
 c=(a+b)//2
 if v>10**c:a=c
 else:b=c
gain=a
assert F(33535624,10**9)**3240 < F(1,10**4770)
assert 20**3888<10**5059
assert F(231,100)*9900<8*(4536-216)-648*18
assert sum(F(231,100)**j/factorial(j) for j in range(12))>10
print(json.dumps(dict(status='PASS',base_gibbs_overlapping_selected=len(sel),gain_decades=gain,gauge_lower_power=20599-gain,Zplus_lower_power=27785-gain,any_spatial_base_reference_Jensen_ceiling_power=9611),indent=2))
