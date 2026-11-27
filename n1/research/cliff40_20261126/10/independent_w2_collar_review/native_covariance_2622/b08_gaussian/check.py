from fractions import Fraction as F
from itertools import product
import json
N=36; eta=F(1,12*N**4)
def direct(b,k):
 states=list(product((0,1),repeat=2))
 E={s:b**(2-sum(s)) for s in states}
 z=sum(x**N for x in E.values())
 total=F()
 for spin in range(2):
  for src in (0,1):
   for j in states:
    if j[spin]!=src: continue
    i=list(j);i[spin]^=1;i=tuple(i)
    a=2*E[i]*E[j]
    total+=(E[i]**(34-k)*E[j]**(k-2)+E[j]**(34-k)*E[i]**(k-2))*a*a/(2*z)
 return total
def r(m):
 b=1+m
 words={k:direct(b,k) for k in (10,12,14)}
 assert all(v==8*(b**k+b**(36-k))/(1+b**36) for k,v in words.items())
 delta=(words[10]+words[14])/2-words[12]
 assert delta==4*(b**22+b**10)*(1-b*b)**2/(1+b**36)
 keep=b**36/(1+b**36)
 assert F(499999,10**6)<keep<F(500001,10**6)
 return dict(U={str(k):float(v) for k,v in words.items()},delta=float(delta),
  conditional_low_occ_retains=float(keep),conditional_low_occ_lost_delta=float(delta*(1-keep)),
  spectator_trace_residual=0)
rows={str(m):r(m) for m in (-eta,F(),eta)}
assert rows["0"]["delta"]==0
assert all(rows[str(m)]["delta"]>3.9e-14 for m in (-eta,eta))
print(json.dumps(dict(N=N,V_s=N**3,F12_color3=2,rows=rows,center_negative_q3_ratio_bound="8 exp(-27648)",
 physical_ambient_Gram_evaluated=False),indent=2))
