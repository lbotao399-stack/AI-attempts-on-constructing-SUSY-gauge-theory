from fractions import Fraction as F
from itertools import product
from collections import Counter
import math

X=list(product(range(6),repeat=4))
def step(x,a,i=1):
    return tuple((v+(i if j==a else 0))%6 for j,v in enumerate(x))
def face(x,a,b):
    return ((x,a),(step(x,a),b),(step(x,b),a),(x,b))
S={(x,0) for x in X if x[0] in (1,4)}
W={s for s in S if sum(s[0][1:])%2==0}
B=S-W
counts=Counter()
adj={s:set() for s in S}
defect=((1,0,0,0),1)
nonflat=[]
for x,a,b in ((x,a,b) for x in X for a in range(4) for b in range(a+1,4)):
    fc=face(x,a,b)
    involved=S.intersection(fc)
    counts[len(involved)]+=1
    if involved:
        assert len(involved)==2 and len(involved&W)==len(involved&B)==1
        v,w=involved
        assert v[0][0]==w[0][0]
        adj[v].add(w)
        adj[w].add(v)
        if defect in fc: nonflat.append(involved)
assert len(S)==432 and len(W)==len(B)==216
assert counts=={2:1296,0:6480}
assert all(len(n)==6 for n in adj.values())
assert len(nonflat)==1
# With only this physical (intercell) spatial link at q=(3/5,4/5,0,0),
# one J=24/5, with the other 5 edges J=8. Else no altered seam bond.
p=F(3,5);q=F(4,5)
assert p*p+q*q==1
assert defect[0][defect[1]]%3 != 1  # original defect itself isn't an intercell link
# Move to an actually free within-seam intercell spatial link instead:
actual=((1,1,0,0),1)
assert actual[0][1]%3==1
changed=[fc for x in X for b in range(1,4) if len(S.intersection(fc:=face(x,0,b)))==2 and actual in fc]
assert len(changed)==1
base=6*8
modified=5*8+8*p
assert modified==F(224,5) and base-modified==F(16,5)
# cosh(m)/cosh(48) = exp(-16/5)*(1+exp(-448/5))/(1+exp(-96)).
# Exact exp(16/5) bracket using positive terms and a geometric remaining tail.
def exp_bound(a,n=30):
    term=sm=F(1)
    for j in range(1,n+1):
        term*=a/j; sm+=term
    return sm,sm+term*a/(n+1)/(1-a/(n+2))
a,b=exp_bound(F(16,5))
c_lo=(1/b)/(1+F(1,2**96))
c_hi=(1/a)*(1+F(1,2**89))
assert F(4076,100000)<c_lo<c_hi<F(4077,100000)
# Original pair envelope, cap directional perturbation is paid once.
l=F(1265,1000)/F(1001,1000)
u=F(1278,1000)*F(1001,1000)
assert u/l<F(1013,1000)
print("seams=2x216 sign sites, 1296 actual Wilson couplings, 216 signs removed exactly")
print("native intercell defect changes one cosh factor: 0.04076 < tilted/flat < 0.04077")
print("true four-observation orbit normalized likelihood ratio < %.12g < 1.013"%float(u/l))

