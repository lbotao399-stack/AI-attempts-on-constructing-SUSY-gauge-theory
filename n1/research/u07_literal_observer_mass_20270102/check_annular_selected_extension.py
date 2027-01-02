from fractions import Fraction as F
from itertools import product

# The physical negative affine square uses one channel weight only
# and the actual selected mask. This diagnostic is exact rational
# arithmetic; it does not prove any physical residual or jet estimate.
vals = [F(-2), F(-1, 3), F(0), F(2, 3), F(3)]
count = 0
for masks in product((False,True), repeat=3):
    for tr in product(vals, repeat=3):
        for af in product(vals, repeat=3):
            # af is the unweighted original selected affine where selected,
            # and its arbitrary placeholder (irrelevant) where unselected.
            extended = tuple(a if s else r for s,a,r in zip(masks,af,tr))
            old = sum(F(1,768)*a*a for s,a in zip(masks,af) if s)
            new = sum(F(1,768)*a*a for s,a in zip(masks,extended) if s)
            assert new == old
            assert all((r-a)==0 for s,r,a in zip(masks,tr,extended) if not s)
            count += 1
# physical unselected affine current = zero; residual may have grade t,
# not grade t^2. Proof-only extension has zero approximation error.
t=F(1,100)
assert abs(t-0)>t*t and t-t==0
print("PASS",count,"exact selected affine mask extensions")
