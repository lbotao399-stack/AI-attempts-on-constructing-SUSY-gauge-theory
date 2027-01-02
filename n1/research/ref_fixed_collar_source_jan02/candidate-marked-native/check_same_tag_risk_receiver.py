"""Exact signed-permutation and complete masked tariff check."""
from collections import defaultdict
from fractions import Fraction as Q
import random
rng=random.Random(2351)
for N in range(1,6):
    singles=[(x,i) for x in range(N) for i in range(3)]
    for b in (False,True):
        def flip(i): return (i[0],2-i[1])
        def s(i): return -1 if i[1]==1 else 1
        def read(i,j):
            return (i,flip(j),s(j)) if b else (flip(i),j,s(i))
        weights={frozenset((i,j)):rng.randrange(20)
            for i in singles for j in singles if i!=j}
        mass=defaultdict(int)
        h=Q(7,11)
        for i in singles:
            for j in singles:
                a,c,sign=read(i,j)
                if a==c: continue
                mask=frozenset((a,c)); mass[mask]+=1
                # Signed permutation preserves all physical endpoints.
                for origin in range(N):
                    assert max(abs(i[0]-origin),abs(j[0]-origin))==max(abs(a[0]-origin),abs(c[0]-origin))
                assert sign*s(j if b else i)==1
        assert set(mass)==set(weights)
        assert all(v==2 for v in mass.values())
        source=sum(w*(1+max(x[0] for x in mask))**3*h*h for mask,w in weights.items())
        converted=sum(weights[mask]*m*(1+max(x[0] for x in mask))**3*h*h for mask,m in mass.items())
        assert converted==2*source
        # Every coefficient and arbitrary finite jet is transported by +/-1.
        for q in range(8):
            jets={(i,j):rng.randrange(-10,11) for i in singles for j in singles if i<j}
            def K(i,j): return 0 if i==j else jets[i,j] if i<j else -jets[j,i]
            H={(i,j):sign*K(a,c) for i in singles for j in singles for a,c,sign in [read(i,j)]}
            for i in singles:
                for j in singles:
                    inv=s(j)*H[i,flip(j)] if b else s(i)*H[flip(i),j]
                    assert inv==K(i,j)
print('PASS: 10 exact mask/tariff domains, 80 arbitrary jet conversions, diagonals and both orientations')
