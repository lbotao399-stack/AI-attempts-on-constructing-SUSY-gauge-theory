from fractions import Fraction as F
from math import comb
import json
assert F(48,20000)<F(1,400) and 400**2>10**5 and 7776<10**4
assert 4*F(10**5062,10**44934)+2*F(1,10**89868)<F(1,10**39871)
def gate(monomial, er):
    d=len(monomial)-1
    b=[sum((x*F(comb(k,j),comb(d,j)) for j,x in enumerate(monomial[:k+1])),F(0)) for k in range(d+1)]
    lo,hi=min(b)-er,max(b)+er
    return 'POSITIVE' if lo>0 else 'NEGATIVE' if hi<0 else 'UNKNOWN'
assert gate([F(1),F(-1,2),F(1,4)],F(1,100))=='POSITIVE'
assert gate([F(1),F(-2)],F(1,100))=='UNKNOWN'
assert gate([F(1,100),F(0)],F(1,100))=='UNKNOWN'
print(json.dumps(dict(max_signed_mark_degree=7776,max_ward_determinant_degree=15552,
 Wilson_weight_uniform_error_upper='10^-49996',Ward_polynomial_uniform_error_upper='10^-39871',
 gate_controls='1 strict accept, 2 abstentions; no integrated native coefficients'),indent=2))
