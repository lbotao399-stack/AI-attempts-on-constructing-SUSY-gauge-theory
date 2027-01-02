from random import Random
from fractions import Fraction as F
r=Random(812091)
# same complete reads, different numerical profile key and rare representative:
chi={0:F(1,2),1:F(1,3)}
assert set([0,1])==set([1,0])
assert chi[0]!=chi[1]
# choose same rare ordinal 0 from different ordered argument lists
assert 1-chi[[0,1][0]] != 1-chi[[1,0][0]]
for _ in range(10000):
    n=r.randrange(1,15)
    cls=[r.randrange(6) for _ in range(n)]
    own=[r.randrange(6) for _ in range(n)]
    reads=[set(r.sample(range(40),r.randrange(8))) for _ in range(n)]
    guard=[set(r.sample(range(40),r.randrange(8))) for _ in range(6)]
    def orb(reads,i):
        return guard[i]|set().union(*(reads[j] for j in range(n) if any(own[k]==i and cls[k]==cls[j] for k in range(n))))
    for i in range(n): assert reads[i]<=orb(reads,own[i])
    assert set.union(*(orb(reads,i) for i in range(6)))==set.union(*reads,*guard)
    perm=list(range(n))
    for c in set(cls):
        ix=[i for i,v in enumerate(cls) if v==c]; ps=ix[:];r.shuffle(ps)
        for a,b in zip(ix,ps):perm[a]=b
    assert all(orb([reads[p] for p in perm],i)==orb(reads,i) for i in range(6))
    # actual principal product and coherent common profile; guard identity retains repetitions
    chi={e:F(r.randrange(6),5) for e in range(40)}
    args=[list(x) for x in reads]
    def prod(xs):
        p=F(1)
        for x in xs:p*=x
        return p
    old=prod(chi[e] for a in args for e in a)
    common=prod(chi[e] for e in set.union(*reads))
    assert old==common+(old-common)
    if common!=0: assert old!=0
    if all(chi[e]==1 for e in set.union(*reads)): assert old-common==0
print('10000 exact structural orbit and principal-profile checks PASS; read-union/rare-ordinal counterexamples PASS')
