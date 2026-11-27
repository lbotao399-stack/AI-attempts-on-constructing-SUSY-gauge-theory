import json
from itertools import product
from fractions import Fraction as F
Q=list(product((0,1),repeat=3))
def transform(a,g):
    return sum(v*(-1)**sum(x*y for x,y in zip(q,g)) for q,v in a.items())
def trial(a, expect_symmetric):
    u=transform(a,(0,0,0)); r=[transform(a,g) for g in [(1,0,0),(0,1,0),(0,0,1)]]
    a_nt=u-a[(0,0,0)]
    diff=u-sum(r)/3
    assert diff/2<=a_nt<=3*diff/2
    if expect_symmetric:
        assert len(set(r))==1
        assert sum(r)/3==r[0]
    return [str(z) for z in [a_nt,diff,*r]]
sym={q:F([10000,4,2,1][sum(q)],123) for q in Q}
aniso={q:F(q==(0,0,1)) for q in Q}
assert transform(aniso,(0,0,0))==transform(aniso,(1,0,0))
sparse={q:F(sum(q)==1) for q in Q}
assert F(3,2)*(transform(sparse,(0,0,0))-transform(sparse,(1,0,0)))==3
cap=F(25,10**9)
gate=cap**2/3
e=F(8036,10**22)
assert 6*e<gate/40
print(json.dumps(dict(symmetric_fixture=trial(sym,True),anisotropic_fixture=trial(aniso,False),
  difference_gate_exact=str(gate),difference_gate_display=float(gate),l70_upper_nt_error=float(6*e),
  one_axis_without_cubic_invalid=True, actual_same_law_source_measurement=False),indent=2))
