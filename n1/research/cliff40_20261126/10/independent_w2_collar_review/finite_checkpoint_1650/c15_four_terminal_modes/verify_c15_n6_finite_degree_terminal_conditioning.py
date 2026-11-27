from fractions import Fraction as F
from math import factorial, prod
from itertools import product
from collections import Counter
from pathlib import Path
from runpy import run_path
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_minimal_tag_cache_identity.py"))
route,weights,o1,o2=(d[x] for x in ("route","weights","o1","o2"))
zero=(0,0,0,0)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def count(base,axis,tail,head):
    out=Counter()
    step=tuple(3*int(axis==j) for j in range(4))
    headsite=plus(base,step)
    for x in product(range(-4,5),repeat=4):
        a=plus(base,x); b=plus(a,step)
        k=route(base,a,tail)+route(a,b,(axis,))-route(headsite,b,head)
        out[k]+=prod(weights[i+4] for i in x)
    return out
c,s=F(3,5),F(4,5)
powers={0:(F(1),F(0)),1:(c,s),2:(c*c-s*s,2*c*s)}
def cmul(a,b): return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def q(cnt):
    m=tuple(sum(k*powers[j][i] for j,k in cnt.items())/81**4 for i in (0,1))
    assert sum(cnt.values())==81**4 and m[0]>F(1,2)
    return m
def co(v):return v[0],-v[1]
def loop(o):
    qa,qb,qc,qd=map(q,(count(zero,0,o,o1),count((3,0,0,0),1,o1,o1),count((0,3,0,0),0,o1,o1),count(zero,1,o,o1)))
    x,y=cmul(cmul(qa,qb),cmul(co(qc),co(qd)))
    assert x>0 and y>0
    return x*x/(x*x+y*y)
assert count((3,0,0,0),1,o1,o1)=={0:43046721}
assert count((0,3,0,0),0,o1,o1)=={0:42864055,1:182666}
assert count(zero,1,o2,o1)=={0:39792465,1:3254256}
a2,b2=loop(o1),loop(o2)
d12=10**12
a0,a1=F(999998799541,d12),F(999998799542,d12)
b0,b1=F(999998455770,d12),F(999998455772,d12)
assert a0*a0<a2<a1*a1 and b0*b0<b2<b1*b1
assert 0<b0<b1<a0<a1<1
assert F(34,10**8)<a0-b1<a1-b0<F(35,10**8)
def I(n,N=22):
    def term(j):return F(1,2**(2*j+n)*factorial(j)*factorial(j+n))
    lo=sum(term(j) for j in range(N))
    q=F(1,4*(N+1)*(N+n+1))
    return lo,lo+term(N)/(1-q)
l,u=I(1)
br=[]
for n,(lo,hi,den) in enumerate(((3328,3329,10**6),(2367,2368,10**9),(5501,5502,10**13),(5323,5324,10**17)),1):
    a,b=I(n+1)
    x,y=(a/u)**4,(b/l)**4
    assert F(lo,den)<x<y<F(hi,den)
    br.append((x,y))
dmin=4*(1-a1)*(a0-b1)*br[1][0];dmax=4*(1-a0)*(a1-b0)*br[1][1]
assert F(3,10**18)<dmin<dmax<F(5,10**18)
print("native source-selected traces distinguish higher modes; z=1 exact L<=4 damping and matched chi2 separation certified")
