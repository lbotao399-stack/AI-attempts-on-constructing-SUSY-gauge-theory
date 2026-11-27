from itertools import product
from fractions import Fraction as Q
from math import factorial,sqrt
from collections import Counter
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
from native48_rational_gram_api import times,div
import json
base=(4,6,5,3); L=16
def ring(j,s):
 a=list(base)
 if j>=0:a[j]=(a[j]+s)%L
 return [((a[0]+i)%L,(a[1]-i)%L,a[2],a[3]) for i in range(L)]
T=ring(-1,0); TT=set(T)
def sig(o,v):
 e=edge(o,v)[0];return qsign(e[:4],e[4],0,1)
def f(r):
 n=24; z=Q(r*r,4)
 v=sum(z**j/(factorial(j)*factorial(j+1)) for j in range(n+1))
 err=z**(n+1)/(factorial(n+1)*factorial(n+2))/(1-z/((n+2)*(n+3)))
 return v,v+err
def mul(x): # positive interval product
 y=(Q(1),Q(1))
 for a in x:y=times(y,a)
 return y
all_factors=set()
out={}
for j,s in product((2,3),(-2,2)):
 S=ring(j,s); SS=set(S)
 cut=[]; counts=Counter()
 rel=[]
 for o in sorted({z for q in TT|SS for z in neighbors(q)}):
  N=set(neighbors(o)); a=N&TT;b=N&SS
  counts[len(a),len(b)]+=1
  if a and b:
   assert len(a)==len(b)==1 and o not in all_factors
   q=next(iter(a));r=next(iter(b)); assert T.index(q)==S.index(r)
   assert sig(o,q)==sig(o,r)==1
   h=sum(sig(o,v) for v in N-{q,r}) # same globally +e0 in all other rings
   assert h in (2,6)
   w=div(times(f(h+2),f(h-2)),times(f(h),f(h)))
   assert w[0]>1
   rel.append(w);cut.append((T.index(q),q,r,o,h))
   all_factors.add(o)
 assert len(cut)==16 and counts[2,0]==32 and counts[0,2]==32
 R=mul(rel)
 assert R[0]>Q(163,37)**2
 out[str((j,s))]=dict(rung_count=len(cut),signed_h_hist=Counter(x[-1] for x in cut),
 exterior_rungs_and_fields=sorted(cut),conditional_factor_hist={str(k):v for k,v in counts.items()},
 settled_antipodal_odds=[float(a) for a in R],exact_pair_odds_lower=str(R[0]),
 lower_on_projective_to_TV_proxy=(sqrt(float(R[0]))-1)/(sqrt(float(R[0]))+1))
all_R=mul((Q(v['exact_pair_odds_lower']),Q(v['exact_pair_odds_lower'])) for v in out.values())
assert all_R[0]>9**4 and len(all_factors)==64
print(json.dumps(dict(source_pairs=out,direct_nonoverlapping_edited_star_count=len(all_factors),
 simultaneous_four_source_antipodal_odds_lower_descriptive=float(all_R[0]),
 projective_TV_row_sum_strict_lower='63/25',actual_TV_row_sum_claimed=False),indent=2))
