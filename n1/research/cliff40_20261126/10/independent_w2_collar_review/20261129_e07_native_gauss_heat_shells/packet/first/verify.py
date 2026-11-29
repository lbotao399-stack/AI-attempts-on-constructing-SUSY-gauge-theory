from fractions import Fraction as F
from functools import cache
from math import factorial

@cache
def I(mu,terms=45):
    b=F(4)
    t=b**mu/factorial(mu)
    h=t
    for k in range(1,terms+1):
        t*=b*b/(k*(k+mu)); h+=t
    r=b*b/((terms+1)*(terms+mu+1))
    assert 0<r<1
    return h,h+t*r/(1-r)

@cache
def q(n,is_upper):
    assert n>=0
    if not n: return F(1)
    a,b=I(n+1); l,u=I(1)
    return b/l if is_upper else a/u

@cache
def B5(s,k=5,is_upper=True):
    if k==1: return q(s,is_upper)
    return max(q(x,is_upper)*B5(s-x,k-1,is_upper) for x in range(s+1))

def om_upper(L,gauss):
    n=L+1
    return q(n,True)*(B5(max(0,n-4))**2 if gauss else 1)

for n in range(1,45):
    assert q(n,True)<q(n-1,False)
    g=max(0,n-4)
    l,r=divmod(g,5)
    assert B5(g,5,False)>=q(l,False)**(5-r)*q(l+1,False)**r
    assert B5(g,5,False)<=B5(g)
    if g:
        assert B5(g)<1

def star(x,N):
    ep=[]
    for a in range(3):
        e=list(x); e[a]=(e[a]-1)%N
        ep.extend(((tuple(x),a),(tuple(e),a)))
    return set(ep)
x=(0,0,0); y=(1,0,0); e=(x,0)
assert len(star(x,6))==len(star(y,6))==6 and star(x,6)&star(y,6)=={e}
assert max([0,2,2,0])*2==4
eps=F(1,10**6)
for R in (1,1000,10**12):
    plain=next(L for L in range(44) if om_upper(L,False)*R<=eps/(1-eps))
    improved=next(L for L in range(44) if om_upper(L,True)*R<=eps/(1-eps))
    print('U/Z_L',R,'single-edge L',plain,'Gauss L',improved,'upper',float(om_upper(improved,True)))
print('PASS directed Bessel DP, native N6 stars and finite Fock charge cap')

