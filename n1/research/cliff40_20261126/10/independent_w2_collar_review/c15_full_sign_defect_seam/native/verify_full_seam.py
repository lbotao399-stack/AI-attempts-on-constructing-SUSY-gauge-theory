from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb,ceil
P=list(product(range(6),repeat=3))
def up(x,a,d=1):return tuple((i+(d if k==a else 0))%6 for k,i in enumerate(x))
def e(x,y): return tuple(sorted((x,y)))
def bond(x,a):return e(x,up(x,a))
E={bond(x,a) for x in P for a in range(3)}
bad={bond((x,y,z),0) for x,y,z in product((1,4),(0,2,4),(0,2,4))}
assert len(E)==648 and len(bad)==18 and bad<=E
uses=Counter()
for x,y in bad:
    paths=[{e(x,up(x,a,s)),e(up(x,a,s),up(y,a,s)),e(up(y,a,s),y)}
           for a in (1,2) for s in (-1,1)]
    assert len(set().union(*paths))==12
    for path in paths:
        assert len(path)==3 and path<=E and not (path&bad)
        uses.update(path)
assert max(uses.values())==2
# Each bad bond has four edge-disjoint good detours, every good edge used at most twice.
g=F(79,10)
b=F(5)
alpha=(2*g-b)/3
assert alpha==F(18,5)
def exp_lower(x,deg=128):
    p=sm=F(1)
    for j in range(1,deg+1):
        p=p*x/j
        sm+=p
    return sm
n=216
T=F(0)
for k in range(1,n//2+1):
    bound=max(6*k-2*(k*k//4),ceil(F(k*(n-k),n)))
    T+=comb(n,k)/exp_lower(2*alpha*bound)
assert T<F(3,10**15) and (1+T)**2-1<F(6,10**15)
# Actual adjacent spatial defect quaternions realizing the native negative bonds.
for q0,q1 in [(F(-3,5),F(4,5)),(F(1),F(0))]:
    assert q0*q0+q1*q1==1
assert -5<F(8)*F(-3,5)<0
print('18 frustrated bonds per temporal seam, 4 detours per defect, good-edge multiplicity <= 2')
print('all 216 sign variables integrated to an enclosure per seam; relative width < %.12g'%float(T))
print('all 432 temporal signs two-seam relative width < 6e-15 before actual measured envelope')

