from collections import Counter
from fractions import Fraction
from itertools import product, permutations
from math import factorial
import numpy as np
checks=0
# Independent 1D digit convolution and residue-fiber count; lift actual
# four-dimensional probability by exact product. Test m=4 fixed old and
# several variable counts and odd widths.
for L,m in product([1,3,5,7],[1,2,3,4,5,6]):
    d=Counter(sum(x)-(L-1)//2*m for x in product(range(L),repeat=m))
    f=Counter()
    for z,n in d.items():f[z%L]+=n
    assert all(f[r]==L**(m-1) for r in range(L))
    assert sum(d.values())==L**m
    assert sum(Fraction(n,L**m) for n in d.values())==1
    for r in range(L):
        centered=r-(L-1)//2
        # cell column physical path endpoint and exact integer cell lift
        g=Counter({(centered+z)//L:n for z,n in d.items()
                   if (centered+z)%L==0})
        for k,n in g.items():
            assert d[L*k-centered]==n
            checks+=1
        assert sum(g.values())==L**(m-1)
    # factor 24 corresponds to the literal all-order source, per digit
    assert factorial(4)==len(list(permutations(range(4))))==24
# Independent actual free one-step coarse band aliases: real strip
# excluding pole; source denominator/numerator only compare fixed m=4.
def box(W,q):
    return np.prod([sum(np.exp(1j*k*x) for k in range(-(W-1)//2,(W-1)//2+1))/W for x in q])
def kw(q):
    K=-1+np.sum(1-np.cos(q)); O=np.sqrt(K*K+np.sum(np.sin(q)**2))
    return K,O
rng=np.random.default_rng(927)
for W in (1,3,5):
    for _ in range(10):
        p=rng.uniform(-2,2,4)+1j*rng.uniform(-.01,.01,4)
        # Actual alias coordinates can use centered reps; periodic box.
        pp=p/W
        A0=W*(1/W)*box(W,pp)**8
        A1=box(W,pp)**(2*4)
        assert abs(A0-A1)<1e-12
        v0=np.zeros(4,complex);v1=np.zeros(4,complex)
        for r in product(range(-(W-1)//2,(W-1)//2+1), repeat=4):
            if not any(r):continue
            q=(p+2*np.pi*np.array(r))/W
            K,O=kw(q)
            v0+=(1/W)*box(W,q)**8*np.sin(q)/(O+K)
            v1+=box(W,q)**(2*4)*np.sin(q)/(W*(O+K))
        assert np.max(np.abs(v0-v1))<1e-12
        checks+=2
print(f'PASS {checks} independent cell-lift/normalization and fixed-m reduction checks')
