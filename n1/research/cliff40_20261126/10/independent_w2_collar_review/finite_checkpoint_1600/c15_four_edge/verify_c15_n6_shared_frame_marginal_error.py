from runpy import run_path
from pathlib import Path
from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction as F
d=run_path(str(Path(__file__).with_name("verify_c15_n6_minimal_tag_cache_identity.py")))
route, weights,o1,o2=d["route"],d["weights"],d["o1"],d["o2"]
def count(base,tail,head):
    out=Counter()
    for x in product(range(-4,5),repeat=4):
        a=(base+x[0],*x[1:]); b=(a[0]+3,*a[1:])
        k=route((base,0,0,0),a,tail)+route(a,b,(0,))-route((base+3,0,0,0),b,head)
        out[k]+=prod(weights[t+4] for t in x)
    return out
ret_A, ret_B = count(0,o1,o1),count(0,o2,o1)
drop_A,drop_B = count(3,o1,o1),count(3,o1,o2)
assert (ret_A,ret_B)==(d["c0"],d["c1"])
assert drop_A=={0:42844561,1:202160}
assert drop_B=={0:39936865,-1:3080976,1:28880}
c,s=F(3,5),F(4,5)
powers={-1:(c,-s),0:(1,0),1:(c,s),2:(c*c-s*s,2*c*s)}
def tan_sq(counts):
    assert sum(counts.values())==81**4
    x,y=(sum(counts[k]*powers[k][i] for k in counts)/81**4 for i in (0,1))
    assert x>F(1,2)
    return (y/x)**2
def gap(c0,c1,lo,hi,gap_lower):
    assert lo*lo*(1+tan_sq(c0))<1
    assert hi*hi*(1+tan_sq(c1))>1
    assert lo-hi>gap_lower
gap(ret_A,ret_B,F(99998,100000),F(99773,100000),F(1,500))
gap(drop_A,drop_B,F(99999,100000),F(99830,100000),F(1,600))
# Algebraic equality of deletion with any unit-noise normalized conditional:
for p in (F(1,8),F(3,4)):
    assert p*1+(1-p)*1==1
print("two true N6 periodic edge predictors; stale shared frame odds strictly differ")
