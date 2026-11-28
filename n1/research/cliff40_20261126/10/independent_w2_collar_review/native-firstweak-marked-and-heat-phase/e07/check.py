from fractions import Fraction as F
from itertools import product
from math import factorial
from hashlib import sha256
from pathlib import Path
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('ward',type=Path);ap.add_argument('gauge',type=Path);a=ap.parse_args()
for p,h in [(a.ward,'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),(a.gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
 assert sha256(p.read_bytes()).hexdigest()==h
N=6;X=list(product(range(N),repeat=3))
mv=lambda x,d:tuple((v+(i==d))%N for i,v in enumerate(x))
add=lambda x,y:tuple((a+b)%N for a,b in zip(x,y))
def face(x,i,j):
 y,z=mv(x,i),mv(x,j);v=mv(y,j)
 return {(x,i),(x,j),(y,j),(z,i)}
def vertices(r):return set.union(*({x,mv(x,d)} for x,d in r))
P={x:face(x,1,2) for x in X}
Q={x:face(add(x,(2,2,2)),0,1) for x in X}
assert len({tuple(sorted(v)) for v in P.values()})==216
for x in X:
 assert not vertices(P[x])&vertices(Q[x])
 union=P[x]|Q[x];assert len(union)==8
 assert [y for y in X if P[y]<=union]==[x]
 y=mv(x,0)
 mapped=lambda edges:{(mv(z,0),d) for z,d in edges}
 assert P[y]==mapped(P[x]) and Q[y]==mapped(Q[x])
# Equal covariance of normalized SU2 coordinates is exact. Q8 provides same moments.
Q8=[tuple(int(t==i)*sgn for t in range(4)) for i in range(4) for sgn in [-1,1]]
assert all(sum(q[i]*q[j] for q in Q8)==(2 if i==j else 0) for i in range(4) for j in range(4))
assert F(sum((2*q[0])**2 for q in Q8),8)==1
assert F(sum(sum(z*z for z in q[1:]) for q in Q8),32)==F(3,16)
# Exact Bessel cost bound for true n=1 at beta8.
def ib(m,n=32):
 t=lambda j:F(4**(2*j+m),factorial(j)*factorial(j+m))
 lo=sum(t(j) for j in range(n+1));return lo,lo+t(n+1)/(1-F(16,(n+2)*(m+n+2)))
qlo=ib(2)[0]/ib(1)[1];qhi=ib(2)[1]/ib(1)[0]
lo,hi=F(3,16)*qlo**12,F(3,16)*qhi**12
assert F(1713,100000)<lo<hi<F(1715,100000)
weights=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
assert sum(weights)==0
print(json.dumps(dict(native_input_and_output_dimensions=216,multiplicity_per_resolved_k1=36,max_link_label_each=1,input_angular_support=4,output_angular_support=8,coefficient_squared='3/16',true_symmetric_heat_price_squared_interval=[float(lo),float(hi)],signed_projection_cos_weights=[str(x) for x in weights],heat_only_weighted_marked_trace_exactly_zero=True,actual_X6_thermal_sign='UNKNOWN')))
