from fractions import Fraction as F
from math import factorial,comb
import json
from itertools import product
def u(h):return sum(x*x for x in h)/4
def series(z,k=0,N=180):
    # Z^(k)(z)=sum z^n/[n!(n+k+1)!]
    a=F(1,factorial(k+1)); b=a
    for n in range(1,N+1):
        a*=z/F(n*(n+k+1));b+=a
    a*=z/F((N+1)*(N+k+2))
    tail=a/(1-z/F((N+2)*(N+k+3)))
    return b,b+tail
def rising(a,k):
    v=F(1)
    for i in range(k):v*=a+i
    return v
def moment(a):
    if any(i%2 for i in a):return F(0)
    b=[i//2 for i in a];n=sum(b);v=F(1)
    for i in b:v*=rising(F(1,2),i)
    return v/rising(F(2),n)
def dense(h,N,mark=False):
    ans=F(0)
    for n in range(2*N+1):
      for a in (a for a in product(range(n+1),repeat=3) if sum(a)<=n):
        a=a+(n-sum(a),)
        raw=moment(a)
        if mark: raw=2*sum(moment(tuple(x+2*(j==i) for j,x in enumerate(a))) for i in [0,1])-raw
        coef=raw
        for x,p in zip(h,a):coef*=x**p/factorial(p)
        ans+=coef
    return ans
def compressed(h,N):
    z=u(h);base=sum(z**n/F(factorial(n)*factorial(n+1)) for n in range(N+1))
    # When truncating exp(q·h) at degree 2N, derivative tests need the
    # base polynomial through N+1 so derivative removes q-polynomial degrees.
    first=sum(z**n/F(factorial(n)*factorial(n+2)) for n in range(N+1))
    mark=2*first+(h[0]**2+h[1]**2)/2*sum(z**n/F(factorial(n)*factorial(n+3)) for n in range(N))-base
    return base,mark
r=(F(3,5),F(4,5),F(0),F(0));s=(F(3,5),F(-4,5),F(0),F(0))
e0=(F(1),F(0),F(0),F(0))
def field(links):return tuple((48-8*len(links))*e+8*sum(q[i] for q in links) for i,e in enumerate(e0))
checks=[field([r]),field([r,r]),field([r,s]),field([r,(F(3,5),F(0),F(4,5),F(0))])]
for h in checks:
 b,m=compressed(h,6)
 assert dense(h,6)==b and dense(h,6,True)==m
worst=[series(F(576),k)[1]-series(F(576),k)[0] for k in (0,2)]
assert all(x<F(1,10**150) for x in worst)
hp,hm=checks[1:3]
lp,up=series(u(hp));lm,um=series(u(hm))
assert lp>um
ratio=(lp/um,up/lm)
def normalized_R(h):
 a,b=series(u(h));c,d=series(u(h),2)
 v=(h[0]**2+h[1]**2-h[2]**2-h[3]**2)/4
 assert v>0
 return v*c/b,v*d/a
print(json.dumps(dict(two_link_star_field=[str(x) for x in checks[0]],
  three_link_shared_leaf_replacements_zero_split=(str(u(hp)),str(u(hm))),
  exact_N6_star_partition_ratio_bounds_rounded=list(map(float,ratio)),
  normalized_bond_R_same_or_opposite_rounded=[list(map(float,normalized_R(h))) for h in (hp,hm)],
  uniform_radial_180_tail_upper='1e-150',dense_degree12_exact_checks=8,
  scope='eliminate central link for fixed exact leaves only, no many-link gauge integral'),indent=2))
