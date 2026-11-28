import json
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
import numpy as np
from check import I
from opposite import Ib,overlap
p=Path('middle-reduction.json')
assert sha256(p.read_bytes()).hexdigest()==Path('middle-reduction.pinned.sha256').read_text().strip()
d=json.loads(p.read_text())
rows=[json.loads(z) for z in Path('middle-cert-nodes.jsonl').read_text().splitlines()]
assert [r['index'] for r in rows]==list(range(98))
centers=[F(z['raw_dyadic_center']) for z in rows];rad=[F(z['error_dyadic']) for z in rows]
assert max(rad)<F(1,10**13)
E=d['exponents'];assert len(E)==len({tuple(z) for z in E})==98
J=[I(F(a),F(b)) for a,b in d['exact_functional_weights']]
X=d['nodes_int']
ex=[sum(e) for e in E]
V=[[F(np.prod([int(z)**a for z,a in zip(v,e)]).item(),16**k) for e,k in zip(E,ex)] for v in X]
R0=np.linalg.inv(np.array([[float(v) for v in x] for x in V]))
R=[[F(float(u)) for u in v] for v in R0]
# Directed inverse power series with exact integer verification:
# choose common dyadic for stored inverse and columnwise powers in exact V.
D=max(f.denominator for r in R for f in r)
RR=np.array([[int(z*D) for z in r] for r in R],dtype=object)
N=np.array([[int(x*16**k) for x,k in zip(v,ex)] for v in V],dtype=object)
Q=RR@N
er=max(sum(abs(int(Q[i,j])-int(i==j)*D*16**ex[j])*F(1,D*16**ex[j]) for j in range(98)) for i in range(98))
assert er<F(1,10**8)
cc=[sum(a*b for a,b in zip(row,centers)) for row in R]
ee=[sum(abs(a)*b for a,b in zip(row,rad)) for row in R]
ec=er/(1-er)*max(abs(a)+b for a,b in zip(cc,ee))
L=sum((abs(a)+b+ec)*2**e[-1] for a,b,e in zip(cc,ee,E))
A=[sum((J[i]*I(R[i][j]) for i in range(98)),I(0)) for j in range(98)]
raw=sum((z*I(m-r,m+r) for z,m,r in zip(A,centers,rad)),I(0))
Neumann=ec*sum(max(abs(z.l),abs(z.h)) for z in J)
tail=sum(Ib(n+1,8)[1]/4*overlap(24,5,n)*overlap(40,4,n) for n in range(21,80))+F(11,4)**64*F(4**81,factorial(81))
tail*=L
lo,hi=raw.l-Neumann-tail,raw.h+Neumann+tail
assert hi<0
assert F(17,10)**6<25
Dcap=75000
out=dict(status='STRICT_ORIGINAL_INTERMEDIATE_NEGATIVE_FIXED_EXTERIOR_NOT_THERMAL',
 theta='pi/2',nodes=98,max_native_node_radius=float(max(rad)),exact_interpolation_residual=str(er),
 exact_moment_nodal_norm_display=float(sum(max(abs(z.l),abs(z.h)) for z in A)),
 Neumann_remainder_abs_display=float(Neumann),harmonic_tail_display=float(tail),coefficient_L_upper_display=float(L),
 raw_interval_exact=[str(lo),str(hi)],raw_interval_display=[float(lo),float(hi)],normalized_strict_upper_bound_exact=str(hi/Dcap),normalized_strict_upper_bound_display=float(hi/Dcap))
print(json.dumps(out))
