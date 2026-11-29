from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial

N=6
sites=list(product(range(N),repeat=3))
def hop(x,a,d): return tuple((v+(d if i==a else 0))%N for i,v in enumerate(x))
def star(x): return {(z,a) for a in range(3) for z in (x,hop(x,a,-1))}
def endpoints(e): return {e[0],hop(e[0],e[1],1)}
for x,a in product(sites,range(3)):
    y=hop(x,a,1); e=(x,a)
    F1=(star(x)|star(y))-{e}
    neb=set.union(*(endpoints(f) for f in F1))-{x,y}
    shell=set.union(*(star(z) for z in neb))-F1-{e}
    rung={f for f in shell if endpoints(f)<=neb}
    assert len(F1)==10 and len(neb)==10
    assert len(shell)==46 and len(rung)==4 and not shell&F1 and e not in shell
    assert sorted(sum(z in endpoints(f) for f in rung) for z in neb)==[0,0]+[1]*8

@cache
def I(mu):
    t=F(4)**mu/factorial(mu); a=t
    for k in range(1,46):
        t*=F(16,k*(k+mu)); a+=t
    r=F(16,46*(46+mu))
    return a,a+t*r/(1-r)
@cache
def q(n,up):
    if not n: return F(1)
    lo,hi=I(n+1); l,u=I(1)
    return hi/l if up else lo/u
@cache
def B(k,n,up):
    if k==1: return q(n,up)
    return max(q(r,up)*B(k-1,n-r,up) for r in range(n+1))
def shell(h,up):
    return max(B(4,r,up)*B(42,max(0,h-2*r),up) for r in range((h+1)//2+1))
assert all(shell(2*max(0,n-24),True)==1 for n in range(25))
assert shell(2,True)==q(1,True)
assert all(shell(2*(n-24),False)<=shell(2*(n-24),True)<1 for n in range(25,34))
for n in (24,25,26,30,33):
    h=2*max(0,n-24)
    print(f"omitted n≥{n}, threshold={h}, extra heat factor ≤{float(shell(h,True)):.10g}")
print('PASS all 648 native edges, 4 doubled constraint rungs, 42 ordinary links, no doubled heat')

