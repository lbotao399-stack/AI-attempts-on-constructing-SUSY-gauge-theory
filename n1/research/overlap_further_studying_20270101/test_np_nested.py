"""Scale and moment checks for the physical two-cluster bound."""
from fractions import Fraction as F
from itertools import product
from math import prod


def moments(n):
    # Unit bump dilates at 1/i. Interpolate the value at 0.
    x = [F(1, i) for i in range(1, n+2)]
    w = [prod(-u/(v-u) for u in x if u != v) for v in x]
    for k in range(n+1):
        assert sum(c*v**k for c, v in zip(w, x)) == int(k == 0)


for n in (1, 2, 3, 5, 12, 22):
    moments(n)

# Exponents are powers of r, s=r^(1+eta).
n = 0
for eta, v, d, dw, cost in product([F(1, 100), F(1, 16), F(1, 3)], range(1, 33),
                                   [3, F(25, 2), 14], [4, 19], [0, 13]):
    eps = eta/8
    a = dw+cost*eta+2
    theta = v+2-F(1, 100)
    target = -a-(1+eta)*(d+eps)+eta*(v+1)
    smooth = -(1+eta)*(d+eps/4)-dw-cost*eta+eta*theta
    discarded = -(1+eta)*(d+eps/4)-dw-eps/8+eta*(v+1)
    changed = (1+eta)*(v+1-d-eps/2)-v-dw-eps/4
    assert min(smooth, discarded, changed) > target
    # Using an extra margin for bump and mesh losses.
    kappa = eps/100
    k = int((v+dw+4)/kappa)+1
    assert (1+eta)*(-d-dw-eps/8+kappa*(k+1)) > target
    assert k+1 > d+dw+eps/8
    n += 1

# Suppress the inner remainder across a second expansion, even when
# the exterior functional has a large fixed cost.
for eta, d, dw in product([F(1, 500), F(1, 64), F(1, 8)], [3, 9, F(25, 2)], [4, 121]):
    a = dw+53*eta+2
    m = int((a+d+1)/eta)+1
    assert -a-(1+eta)*(d+F(1, 20))+eta*(d+m+1) > 0
print("Nested measurements:", n, "scale comparisons, moment and high-order tail checks")
