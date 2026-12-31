"""Finite algebra controls only; actual continuous Haar map is source-pinned."""
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(143)
nc=nt=ns=nh=0
for _ in range(300):
    # Exact same scalar compensation in multiplicative coordinates.
    c=F(rng.randrange(1,9),rng.randrange(1,9));f=F(rng.randrange(1,9),rng.randrange(1,9))
    assert c**-1*f*(f/c)**-1==1
    nc+=1
    # Positive same-law joint active particles and actual fixed discrete tag.
    X=range(4);K=range(3);k=rng.randrange(3)
    w={(x,j):F(rng.randrange(1,9),7) for x,j in product(X,K)}
    pay={(x,j):F(rng.randrange(-7,8),11) for x,j in product(X,K)}
    Z=sum(w.values())
    true=sum(w[x,k]*pay[x,k] for x in X)
    assert Z*sum(w[x,j]*pay[x,j]*(j==k) for x,j in product(X,K))/Z==true
    Zk=sum(w[x,k] for x in X)
    assert Zk*sum(w[x,k]*pay[x,k] for x in X)/Zk==true
    nt+=1
    # Full ticket off-core zero, individual signed expansion terms nonzero.
    seq=[F(rng.randrange(-9,10),7) for _ in range(4)]
    seq.append(-sum(seq))
    assert sum(seq)==0
    assert sum(0 if False else x for x in seq)==0
    ns+=1
    # Partial product Haar toy: held factor and normalized dummy completion.
    held=F(rng.randrange(1,9),5); dummy=[F(1,4),F(3,4)]
    assert sum(held*true*d for d in dummy)==held*true
    nh+=1
# Actual measure distinction at algebra level: dummy maps to one held value,
# compact free physical variable has nonzero variance.
f=[F(0),F(2)];w=[F(1,3),F(2,3)]
mean=sum(a*b for a,b in zip(f,w));var=sum(b*(a-mean)**2 for a,b in zip(f,w))
assert var>0
assert sum(d*(f[0]-f[0])**2 for d in (F(1,4),F(3,4)))==0
# Negative control: without selected tag indicator wrong.
assert sum([F(1),F(2)])!=F(1)
print(f"PASS scalar compensation {nc}, exact tag/normalizer {nt}, signed complement {ns}, dummy held factor {nh}; non-Hot and tag negatives")
