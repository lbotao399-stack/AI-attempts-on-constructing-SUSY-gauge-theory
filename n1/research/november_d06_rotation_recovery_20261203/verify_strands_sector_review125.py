"""R125 independent combinatorial SU(2) and staggered physical multiplier checks."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

@lru_cache(None)
def fusion(js):
    if not js: return frozenset([0])
    return frozenset(z for j in fusion(js[:-1]) for z in range(abs(j-js[-1]), j+js[-1]+1,2))
cnt=0
for n in range(1,6):
    for l in product(range(5),repeat=n):
        for t in [(),(2,),(2,2)]:
            s=l+t  # twice each incident spin, incl 0, 1 or 2 actual adjoint terminal reps
            if 0 not in fusion(s): continue
            groups=[j for j,c in enumerate(s) for _ in range(c)]
            r=len(groups)//2
            assert len(groups)==2*r and max(s)<=r
            assert all(groups[i]!=groups[i+r] for i in range(r))
            cnt+=1
print('PASS',cnt,'Clebsch–Gordan-supported profiles: antipodal interval matching incl terminal groups')
# Sum both true separated thermal arcs directly; compare as a cyclic group algebra identity.
# z^B=1; cos(v(d+1/2))/cos(v/2) = (z^(d+1)+z^(-d))/(z+1), where defined.
checks=0
for B in (5,6,7,8,9,11,16,17,24):
    for b in range(2,12):
        if b*B%2: continue
        k=b//2
        for q in map(lambda z:F(*z),[(1,5),(1,2),(4,5)]):
            lam=q**b; N=B*b
            a=[F(0)]*B
            for d in range(B):
                t=d*b+k; u=d*b+b-k
                wd=(q**t+q**(N-t)+q**u+q**(N-u))/2
                assert min(t,N-t,u,N-u)>=k
                a[(d+1)%B]+=wd; a[-d%B]+=wd
            dena=[(1+lam*lam)*a[i]-lam*(a[(i-1)%B]+a[(i+1)%B]) for i in range(B)]
            scalar=(q**k+q**(b-k))*(1-lam)*(1-lam**B)
            assert dena==[scalar,scalar]+[0]*(B-2)
            # Unfactored DC upper budget, no discarded backward arc. Compare after cancelling common 1-q^N.
            assert F(b)*(q**k+q**(b-k))/(1-lam) <= (1+q)/(1-q)
            # Ratios staggered/point and staggered/box (common divided-difference factors cancel)
            ratio=(q**k+q**(b-k))/(1+lam)
            b_over_F=F(b*b)*(1-q)**2*lam/(q*(1-lam)**2)
            assert 0<ratio<=1 and 0<b_over_F<=1
            checks+=1
print('PASS',checks,'exact all-frequency group-algebra staggered identities + per-bin DC and box guards')
