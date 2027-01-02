from fractions import Fraction as Q
import random
rng=random.Random(20270102)
for _ in range(200):
    L=rng.choice([3,5,9])
    w=Q(3,2) # exp(a L)
    q=[(rng.randrange(5),Q(rng.randrange(-10,11),7)) for _ in range(6)]
    rhs=w**8*sum(w**d*abs(v) for d,v in q)**2/2
    lhs=sum(w**(8+d+e)*abs(v*u)/2 for d,v in q for e,u in q)
    assert rhs==lhs
    for k in [3,4]:
        c=[(tuple(rng.randrange(5) for j in range(k)),Q(rng.randrange(-10,11),7)) for _ in range(5)]
        assert sum(w**(4*k+2*sum(ds))*abs(v) for ds,v in c)==w**(4*k)*sum(w**(2*sum(ds))*abs(v) for ds,v in c)
        actual=[(tuple(d+rng.randrange(4) for d in ds),v) for ds,v in c]
        assert sum(w**(4*k+2*sum(ds))*abs(v) for ds,v in actual)<=w**(10*k)*sum(w**(2*sum(ds))*abs(v) for ds,v in c)
print("PASS 200 exact rational complete scalar-weight identities and H-prefix upper bound (ell pair and C3/C4).")
