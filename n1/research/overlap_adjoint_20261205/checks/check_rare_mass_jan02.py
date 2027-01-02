from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict
import random
r=random.Random(239)
for _ in range(4000):
    J=list(range(r.randrange(1,6)));a={e:Q(r.randrange(5),4)for e in J}
    args=[[r.choice(J)for _ in range(r.randrange(1,5))]for k in range(r.randrange(5))]
    active={e for e in J if a[e]<1}
    weights=[]
    for L in args:
        pre=Q(1);w=[]
        for e in L:w.append((1-a[e])*pre);pre*=a[e]
        weights.append(w)
    buckets=defaultdict(Q)
    for choice in product(*(range(len(L)) for L in args)):
        T=frozenset(L[j]for L,j in zip(args,choice));v=Q(1)
        for w,j in zip(weights,choice):v*=w[j]
        buckets[T]+=v
    assert 0<=sum(buckets.values())<=1
    assert all(0<=v<=int(T<=active)for T,v in buckets.items())
    assert all(T for T in buckets) if args else set(buckets)=={frozenset()}
    p=Q(1,100)
    assert sum(p**len(T)for T in buckets)<=((1+p)**len(J)-int(bool(args)))
print('4000 exact actual ordinal mass/event-set grouping cases PASS')
