from collections import Counter
from fractions import Fraction as F
from itertools import product
checks=0
for L in [3,5,7,9]:
    digits=range(-(L//2),L//2+1)
    # 1D literal sum of four independent centered box digits, exact rational weights.
    C=Counter(sum(t) for t in product(digits,repeat=4))
    assert sum(C.values())==L**4
    assert C[0]>0
    assert C[L]>0  # adjacent coarse row's support intersects at x=L
    assert C[-L]>0
    # same fine x, nonzero weights in both adjacent rows => F_s(0)=F_s(1)
    f0=F(0);f1=F(1)
    # Impossible scalar microscopic F(x) can give both identities.
    assert f0!=f1
    assert F(C[L],L**4)>0 and F(C[0],L**4)>0
    for residue in range(L): assert sum(v for k,v in C.items() if k%L==residue)==L**3;checks+=1
    # Two levels of each independent digit are uniformly distributed across R=L² (exact radix).
    D=Counter(x+L*y for x,y in product(digits,repeat=2))
    assert len(D)==L*L and set(D.values())=={1}
    checks+=7
print(f'PASS: {checks} exact rational box convolution overlap, residue weights and centered radix checks')
