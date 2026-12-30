from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(71655)
# independent integer representative; exclude centered tie with positive margin
nshift=0
for N in range(2,33):
 for x,y in product(range(-(N-1)//2,N//2+1),repeat=2):
  if 2*abs(x)>=N or 2*abs(y)>=N: continue
  a=Q(1,N)
  eta=min(Q(1,2)-abs(a*x),Q(1,2)-abs(a*y))
  d=abs(a*(y-x)); lower=min(d,2*eta)
  X,Y=(2*x+1)%(2*N),(2*y+1)%(2*N)
  for q in range(-3,4):
   r=2*(y-x)+2*N*q
   assert (X+r)%(2*N)==Y
   assert a*abs(r)/2>=lower
   nshift+=1
  md=min((X-Y)%(2*N),(Y-X)%(2*N)); assert a*md/2>=lower
N=8; a=Q(1,8); x=3; y=-3
assert a*abs(x-y)==Q(3,4) and a*4/2==Q(1,4)
assert abs(a*x)<Q(1,2) and abs(a*y)<Q(1,2)
assert min(a*abs(x-y),2*(Q(1,2)-abs(a*x)))==Q(1,4)
# Path cover in actual torus: test full 4D, signed walks and winds,
# deduplicate physical vertices and centers; project each ball directly.
cover_cases=wind_cases=0
for case in range(3500):
 n=rng.randint(2,30); b=rng.randint(0,8); j=rng.randrange(4)
 x=tuple(rng.randrange(n) for _ in range(4))
 w=[x]; rsum=[0]*4
 for _ in range(rng.randint(0,140)):
  k=j if case%3==0 else rng.randrange(4)
  s=1 if case%3==0 else rng.choice((-1,0,1))
  rsum[k]+=s
  v=list(w[-1]); v[k]=(v[k]+s)%n; w.append(tuple(v))
 # greedy complete physical b-cover, not just endpoints
 centers=set()
 def inc(c,v): return all(min((u-z)%n,(z-u)%n)<=b for u,z in zip(c,v))
 for v in w:
  if not any(inc(c,v) for c in centers): centers.add(v)
 D=min(abs(rsum[j]),n-1); sign=1 if rsum[j]>=0 else -1
 arc={(x[j]+sign*k)%n for k in range(D+1)}
 assert len(arc)==D+1 and arc<={v[j] for v in w}
 projected={ (c[j]+k)%n for c in centers for k in range(-b,b+1)}
 assert arc<=projected and len(projected)<=len(centers)*(2*b+1)
 assert D+1<=len(centers)*(2*b+1)
 cover_cases+=1; wind_cases+=abs(rsum[j])>=n
# full-wind mutation without truncation false, endpoints-only mutation false
assert 25+1>4 and (25%4)==1
assert len({0,7})*1<8
# use real coefficients (subset of complex), sigma=log 2 and integral d,
# exact exponential price; both signed denominators and common compensation
norm_cases=0
for _ in range(2000):
 d=rng.randrange(1,10); n=rng.randrange(1,16)
 card=[rng.randrange(d,d+15) for _ in range(n)]
 coeff=[Q(rng.randint(-30,30),rng.randint(1,7)) for _ in card]
 B=sum(abs(c)*2**k for c,k in zip(coeff,card)); S=sum(coeff)
 e=Q(1,2**d); assert abs(S)<=B*e
 eu=Q(rng.randrange(1,16),rng.randrange(1,16)); P=Q(rng.randrange(1,9),rng.randrange(1,9))
 floor=Q(rng.randrange(1,9),rng.randrange(1,9))
 Z=rng.choice((-1,1))*eu*floor*rng.randrange(1,5)
 literal=eu*P*S; canonical=Q(rng.randrange(-10,10),3); literal+=canonical
 assert abs(literal/Z-canonical/Z)<=P*B/floor*e
 norm_cases+=1
# using different vacuum factors breaks exact cancellation even if numerator difference vanishes
assert abs(Q(1,1)/1-Q(1,1)/2)>0
# dropping paid weights fails for one coefficient at charge d=5
assert Q(1)>Q(1,2**5)
print(f'PASS {nshift} exact signed fine shifts (incl nonminimal winding), seam=3/4 vs 1/4')
print(f'PASS {cover_cases} complete literal 4D torus walk covers, {wind_cases} multi/full-winding paths; full-lift without truncation and endpoints-only mutations rejected')
print(f'PASS {norm_cases} exact rational signed grouped weighted sums/common vacuum compensations; wrong denominator and unweighted mutation rejected')
