import json
from fractions import Fraction as F
from math import prod
N=36
centers=(0,10,12,14)
fixed={(t-1)%N for t in centers}|set(centers)
free=tuple(t for t in range(N) if t not in fixed)
assert len(fixed)==8 and len(free)==28 and 20 in free
def trace(rs,twist=False):
    M=((F(1),F(0)),(F(0),F(1)))
    for i,r in enumerate(rs):
        r=-r if twist and i==0 else r
        Q=((1+r,1-r),(1-r,1+r))
        M=tuple(tuple(sum(M[a][k]*Q[k][b] for k in range(2)) for b in range(2)) for a in range(2))
    return (M[0][0]+M[1][1])/2**len(rs)
def check(rs):
    p=prod(rs); u=trace(rs); t=trace(rs,True)
    assert u==1+p and t==1-p and u-t==2*p
    assert (u-t)/u==2*p/(1+p)
    return float(p),float((u-t)/u)
def work():
    mild=F(1,4)
    assert 2*mild**28<F(1,10**16)
    # Frozen normalized semiring 1±r from exact rational r; no field samples.
    R=(F(1,5),)*28
    checks=dict(small=check(R),almost_aligned=check((F(999,1000),)*28),
      opposite=check((F(-999,1000),)+(F(999,1000),)*27), exact_cancel=check((F(),)+(F(999,1000),)*27))
    return dict(frozen_time_bonds=sorted(fixed),free_bond_count=len(free),twist_bond=20,
      max_conditional_contrast_uniform_tanh_quarter_display=float(2*mild**28/(1-mild**28)),
      reports=checks, actual_native_exterior_integration=False)
print(json.dumps(work(),indent=2))
