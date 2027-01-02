from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(3571)
for k in range(500):
    U=F(rng.randint(2,8)); R=F(rng.randint(2,8))
    a={(m,n):F(rng.randint(0,20),rng.randint(1,9)) for m,n in product(range(6),repeat=2)}
    B=sum(c*U**m*R**n for (m,n),c in a.items())
    assert sum(c for (m,n),c in a.items() if m>=1 and n>=1)*U*R<=B
    assert sum(c for (m,n),c in a.items() if m>=2 and n==0)*U**2<=B
    assert sum(c for (m,n),c in a.items() if m==0 and n>=3)*R**3<=B

def matching(d,s,p):
    if d==0:return F(1)
    return s*matching(d-1,s,p)+(d-1)*p*matching(d-2,s,p) if d>=2 else s
# A complete row cap pays all partner choices, not merely each entry.
for d in range(1,11):
    for _ in range(25):
        s=F(rng.randint(1,9),10); q=F(rng.randint(1,9),40)
        p=q*q/max(1,d-1)
        assert matching(d,s,p)<=(s+2*q)**d
        if d==2: assert matching(d,s,p)-s*s==p
print("PASS 500 positive bivariate coefficient extractions, 250 exact matching recurrences, exact two-letter pair")
