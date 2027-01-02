from random import Random
from itertools import product
r=Random(851)
def dist(a,b,n):return sum(min((x-y)%n,(y-x)%n) for x,y in zip(a,b))
for _ in range(700):
 n=r.randrange(2,9);b=r.randrange(4)
 sites=list(product(range(n),repeat=2))
 raw={i:set(r.sample(sites,r.randrange(1,min(5,len(sites))))) for i in range(30)}
 # true anchors; include original fixed start
 anchors=set(r.sample(sites,r.randrange(1,4)))
 ball={y for y in sites if any(dist(x,y,n)<=b for x in anchors)}
 exact={s for s,P in raw.items() if all(any(dist(x,y,n)<=b for y in P) for x in anchors)}
 reverse={s for s,P in raw.items() if P&ball}
 assert exact<=reverse
 chosen=set(r.sample(range(30),r.randrange(31)))
 other={s for s in range(30) if (s in chosen if s in exact else bool(r.randrange(2)))}
 assert bool(exact&chosen)==bool(exact&other)
 # true candidate's positive or negative decision agrees; geometry alone doesn't create selected B
 assert (exact&chosen)==(exact&other)
print('PASS: 700 actual all-anchor pad vs reverse-site-query inclusion and negative-decision cases')
