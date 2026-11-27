from itertools import product
from math import prod
from fractions import Fraction as F
import json
N=36; beta=8
Q=list(product((0,1),repeat=3))
r=tuple((F(1+i,7),)*27+(F((-1)**i,9),) for i in range(3))
P=list(map(prod,r))
tw={g:prod(1+(-1)**ga*pa for ga,pa in zip(g,P)) for g in Q}
s={q:sum(tw[g]*(-1)**sum(ga*qa for ga,qa in zip(g,q)) for g in Q)/8 for q in Q}
assert s=={q:prod(pa for i,pa in enumerate(P) if q[i]) for q in Q}
assert sum(s.values())==tw[(0,0,0)]
pairs=[(18,20),(18,24),(20,24)]
freeze={35,0,*range(9,15)}
for pair in pairs: assert not set(pair)&freeze
def sg(t,x1):return (-1)**sum(b<t for b in pairs[x1//12])
ts=[sum(sg(t,x)*sg((t+1)%N,x) for x,y in product(range(N),repeat=2)) for t in range(N)]
assert {t for t in range(N) if ts[t]!=1296}=={18,20,24}
assert all(ts[t]==-432 for t in (18,20,24))
sp=sum(sg(t,x)!=sg(t,(x+1)%N) for t,x,y in product(range(N),repeat=3))
tp=sum((1296-z)//2 for z in ts)
assert (sp,tp)==(432,2592)
assert all(sg(t,x)==1 for t,x in product([35,0,1,*range(9,16)],range(N)))
print(json.dumps(dict(walsh_monoterm_tests=len(s),paired_negative_P_axis=3,
  changed_temporal_plaquettes=tp,changed_spatial_plaquettes=sp,
  unaveraged_weight_ratio_exact="exp(-48384)",
  symmetric_base_ratio_upper="8 exp(-27648)",native_global_moment_measured=False),indent=2))
