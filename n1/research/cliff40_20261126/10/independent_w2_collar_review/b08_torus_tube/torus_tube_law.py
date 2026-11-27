import json
from fractions import Fraction as F
from math import log,log10,log1p
V=6**4;E=4*V;Q=F(59**2,5184);Qp=39;beta=8
assert 0<Q<1 and E*F(38,39)**E<F(1,10**50)
C=F(33,2)
s=F(1,2592)+2*Q/V;t2=16*Q/V
# Relative to a^(d/4), d/4=3888.
# C_{d-j}/a^(d/4) <= exp(j/4) a^(-j/4).
B=3*s*s/19+10*s*t2/(19*4)+8*t2*t2/(19*19)
assert B<F(34,10**7)
tube_log=E*log10(float(Q/Qp))+beta*float(C*(Q+Qp))/log(10)-log1p(-E*(38/39)**E)/log(10)
print(json.dumps(dict(Q=str(Q),thick_Q=Qp,links=E,Wilson_cost_each_unit_q=str(C),
    fixed_section_pure_Wilson_log10_upper_diagnostic=tube_log,
    max_compressed_internal=str(s),max_cross_norm_squared=str(t2),
    Pf_relative_cap_rational=str(B),Pf_relative_cap_decimal=float(B)),indent=2))
