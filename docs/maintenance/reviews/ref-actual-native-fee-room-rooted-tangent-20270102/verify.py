from fractions import Fraction as F
from itertools import product, combinations
from math import factorial
# Tuple position normalization, repeats, signed arbitrary mark, exact derivative.
N=[0,1,2]
ncheck=0
for k in range(1,6):
    for z in product(N,repeat=k):
        for p in range(3):
            u=[F(1),F(-2),F(3)];v=[F(0),F(0),F(0)];v[p]=F(-1)
            p0=[F(1)]+[F(0)]
            for x in z:p0=[p0[0]*u[x],p0[1]*u[x]+p0[0]*v[x]]
            w=sum(v[z[i]]*__import__('math').prod(u[z[j]] for j in range(k) if i!=j) for i in range(k))
            assert p0[1]/factorial(k)==w/(k*factorial(k-1))
            ncheck+=1
# Mask injection with overlapping left supports and distinguished right/left.
leaves=[{0,1},{1,2},{2,3}]
allD=[set(c) for k in range(1,5) for c in combinations(range(4),k)]
for mask in range(1,8):
    ll=[l for i,l in enumerate(leaves) if mask&(1<<i)];union=set.union(*ll)
    ds=[d for d in allD if d<=union and all(d&l for l in ll)]
    inj={tuple(tuple(sorted(d&l)) for l in ll) for d in ds}
    assert len(inj)==len(ds)
    for j in range(len(ll)+1): # last position a right mark
        kappa=F(5,3)
        lhs=sum(kappa*__import__('math').prod(F(len(d&l)*(3 if i==j else 1),7) for i,l in enumerate(ll)) for d in ds)
        rhs=__import__('math').prod(kappa*sum(F(k*(3 if i==j else 1),7) for k in range(1,len(l)+1) for _ in combinations(l,k)) for i,l in enumerate(ll))
        assert lhs<=rhs
        ncheck+=1
print(ncheck,'exact repeated-cluster derivative and distinct mask/mark checks PASS')
