from fractions import Fraction as F
from itertools import product
import json
Q=list(product((0,1), repeat=3))
items={q:F((sum(q)+1)**2,257) for q in Q}
by_k=[sum(x for q,x in items.items() if sum(q)==k) for k in range(4)]
qt=[sum(x for q,x in items.items() if q[i] and not any(q[:i])) for i in range(3)]
tail=sum(by_k[1:])
assert sum(qt)==tail
s1=(F(1),F(1),F(0),F(0))
s2=(F(3,2),F(0),F(1,2),F(0))
assert sum(s1)==sum(s2) and sum(i*x for i,x in enumerate(s1))==sum(i*x for i,x in enumerate(s2))
assert sum(s1[1:])==2*sum(s2[1:])
eps=F(7,10**9); app=F(1,10**8); E=(eps+app)**2
assert 2*E<F(25,10**9)**2
print(json.dumps(dict(qt=[str(x) for x in qt],exact_union=str(tail), 
  source_norm_error_cap=str(eps),projected_head_measured_cap=str(app),curvature_cap=str(E),
  central_derivative_cap_squared=str(2*E),matched_native_value_available=False),indent=2))
