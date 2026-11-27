from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import prod
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_shared_frame_marginal_error.py"))
o1,o2,route,weights = (d[x] for x in ("o1","o2","route","weights"))
def add(x,y):return tuple(i+j for i,j in zip(x,y))
zero=(0,0,0,0)
def axis1_count(tail,head):
    ans=Counter()
    a1=(0,3,0,0)
    for x in product(range(-4,5),repeat=4):
        y=add(x,a1)
        k=route(zero,x,tail)+route(x,y,(1,))-route(a1,y,head)
        ans[k]+=prod(weights[i+4] for i in x)
    return ans
E,F2=axis1_count(o1,o1),axis1_count(o2,o1)
assert E=={0:43046721} and F2=={0:39792465,1:3254256}
def enclose(ct,lo,hi):
    theta=d["tan_sq"](ct)
    assert lo**2*(1+theta)<1<hi**2*(1+theta)
retA,retB,dropA,dropB=(d[x] for x in ("ret_A","ret_B","drop_A","drop_B"))
den=10**8
intervals=((retA,99998774,99998776),(retB,99772666,99772668),
           (F2,99806098,99806100),(dropA,99999291,99999293),(dropB,99829851,99829853))
for ct,l,u in intervals:enclose(ct,F(l,den),F(u,den))
d1=(F(99998774-99772668,den),F(99998776-99772666,den))
d2=(F(99806098,den)-1,F(99806100,den)-1)
d3=(F(99829851-99999293,den),F(99829853-99999291,den))
for (a,b),(l,u) in zip((d1,d2,d3),((226,227),(-195,-193),(-170,-168))):
    assert F(l,10**5)<a<b<F(u,10**5)
assert d1[0]+d2[0]>0>d1[1]+d2[1]+d3[1]
assert d1[0]>0>d2[1]
print("exact native conditional mixed signs positive (true deletion), negative (stale shared frame)")
