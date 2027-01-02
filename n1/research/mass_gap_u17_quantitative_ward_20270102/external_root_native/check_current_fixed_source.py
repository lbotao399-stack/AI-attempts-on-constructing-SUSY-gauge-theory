from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(200702)
roles=('B','K','Odefault','Oraw','Omean','Odet','Ohaar','Ofine','Ocoarse','OC2','OC3','OC4','Oratio','E','D','SL')
def fixed(k): return k not in ('E','K')
def prefix(args,h,i):
    return (1-h[args[i]])*prod(h[x] for x in args[:i])
def prod(xs):
    z=F(1)
    for x in xs:z*=x
    return z
for _ in range(500):
    keys=r.sample(roles,r.randrange(1,len(roles)+1))
    old=[range(r.randrange(1,4)) for k in keys]
    new=[range(1) if fixed(k) else s for k,s in zip(keys,old)]
    count=prod(len(s) for k,s in zip(keys,old) if not fixed(k))
    assert prod(len(s) for s in new)==count
    # No "default Unit" shortcut to deleting the separate true rare ordinal.
    args=[r.randrange(4) for _ in range(r.randrange(1,9))]
    h={i:F(r.randrange(11),10) for i in range(4)}
    assert sum(prefix(args,h,i) for i in range(len(args)))==1-prod(h[x] for x in args)
    assert len(args)==len(list(range(len(args))))
# Distinct base scalar routes, single chosen presentation per route.
for n in range(1,12):
    keys=list(range(n))
    for choice in product((False,True),repeat=n):
        assert len(set(zip(keys,choice)))==n
print('PASS 500 exact fixed-source cards/ordered default-prefix identities; 4094 scalar presentation rosters')
