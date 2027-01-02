from fractions import Fraction as Q
from itertools import product
from math import factorial
# Use actual exterior monomial multiplication, preserving order.
def mul(a,b):
    c={}
    for u,v in a.items():
        for s,t in b.items():
            if set(u)&set(s):continue
            key=tuple(sorted(u+s)); sign=(-1)**sum(i>j for i in u for j in s)
            c[key]=c.get(key,0)+sign*v*t
    return {k:v for k,v in c.items() if v}
def scalar(x):return {():x} if x else {}
def prodw(a):
    c=scalar(1)
    for x in a:c=mul(c,x)
    return c
roles=(("E",0),("E",1),("S",0),("Rat",0),("K",0),("K",1),("B",0),("Graph",0),("Log",0))
K={0:{():Q(1,2),(0,1):Q(3,7)},1:{(2,):Q(4,9),(3,):Q(5,11)}}
n=0
for seq in product(roles,repeat=4):
    if len(set(seq))<4:continue
    E={0:Q(2,3),1:Q(2,3)} # numbered equal-valued copies
    S={0:Q(0)}
    alpha=Q(1);ks=[];whole=[]
    for r,j in seq:
        if r in ("E","S"):
            v=(E if r=="E" else S)[j];alpha*=v;whole.append(scalar(v))
        elif r=="K":ks.append(K[j]);whole.append(K[j])
        else:whole.append(scalar(1))
    assert prodw(whole)==mul(scalar(alpha),prodw(ks))
    n+=1
# Separate true failed-mask clipped and leftover pieces.
for t in (Q(1,7),Q(1,3),Q(1)):
    for r0 in range(1,20):
        r=t*(1+Q(r0,9))
        for bf in (Q(0),Q(1,16),Q(1,8)):
            current=bf*t*r;residual=r*r/2-current
            assert residual>=3*r*r/8 and current+residual==r*r/2
            n+=1
# One numbered factorial in the component, even for equal scalar values.
for m in range(12):
    counts=[0,m,0]
    assert factorial(counts[0])*factorial(counts[1])*factorial(counts[2])==factorial(m)
    n+=1
print("PASS",n,"exact ordered factor and disjoint Wilson checks")
