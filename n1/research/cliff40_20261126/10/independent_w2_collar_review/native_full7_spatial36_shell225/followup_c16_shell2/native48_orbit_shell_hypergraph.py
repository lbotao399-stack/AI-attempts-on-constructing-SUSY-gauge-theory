from native48_pilot import R
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
from itertools import combinations,product
from collections import Counter,defaultdict
import json
N=16
A={((4+i)%N,(6-i)%N,j,3) for i in range(N) for j in (5,7)}
O={x for q in A for x in neighbors(q)}
B={x for y in O for x in neighbors(y)}-A
V={x for y in B for x in neighbors(y)}-O
C1={x for y in V for x in neighbors(y)}-A-B
W={x for y in C1 for x in neighbors(y)}
pts=[(4,5,5,5),(5,5,4,5)]
assert len(C1)==1504 and len(W)==3136 and V<=W and set(pts)<=V
row=R[0]
def sp(y,o):
 e,d=edge(y,o)
 return qsign(e[:4],e[4],0,1),int(d*row.get(e,0))
def tag(o):return 'V928' if o in V else 'Wfar2208'
front=sorted(C1&(set(neighbors(pts[0]))|set(neighbors(pts[1]))))
assert len(front)==10 and len(set(neighbors(pts[0]))&set(neighbors(pts[1]))&C1)==1
degree=Counter(); pairs=Counter(); factor_records=[]; bucket=Counter(); regionmark=Counter()
for y in sorted(C1):
 o=sorted(neighbors(y));x=[j for j in o if j in V]
 degree[len(x)]+=1
 for a,b in combinations(x,2):pairs[a,b]+=1
 lf=[(q,*sp(y,q)) for q in o]
 factor_records.append(dict(even=y,odd=[dict(site=o,region=tag(o),sign=s,phase=p) for o,s,p in lf]))
 if y in front:
  k=sum(1<<i for i,o0 in enumerate(pts) if o0 in o);bucket[k]+=1
  regionmark['responding_fields']+=sum(p!=0 for q,s,p in lf)
assert sum(degree.values())==1504 and bucket=={1:4,2:5,3:1}
rest=Counter();spill=Counter();K=H=0;direct_count=0
for y in C1-set(front):
 rec=[sp(y,o) for o in neighbors(y)]
 a=sum(p for p,q in rec);s=sum(p*q for p,q in rec);ss=-sum(p*q*q for p,q in rec);g=a*a
 rest[g]+=1;spill[g]+=2*(s*s+a*ss)
for o in product(range(N),repeat=4):
 if not sum(o)%2 or o in O or o in pts:continue
 for y in neighbors(o):
  if y in C1:continue
  s,m=sp(o,y);K+=s;H-=s*m*m;direct_count+=1
assert direct_count==248699
with open('native48_orbit_shell_odd2_input.txt','w') as f:
 print(len(front),file=f)
 for y in front:
  rec=[(pts.index(o) if o in pts else 2,*sp(y,o)) for o in sorted(neighbors(y))]
  print(*(a for t in rec for a in t),file=f)
 for o in pts:
  rec=[sp(o,y) for y in sorted(neighbors(o)) if y not in C1]
  print(len(rec),*(a for t in rec for a in t),file=f)
  regionmark['responding_direct']+=sum(m!=0 for a,m in rec)
print(json.dumps(dict(odd_vertices=[dict(site=o,region=tag(o)) for o in sorted(W)],
 C1_factors=factor_records,core_V_degree_hist=degree,V_V_pair_multiplicity_hist=Counter(pairs.values()),V_pairs=len(pairs),
 release_pair=pts,front=front,shared_C1=sorted(set(neighbors(pts[0]))&set(neighbors(pts[1]))&C1),
 schedule_bucket_counts={str(k):v for k,v in bucket.items()},actual_local_marks=regionmark,
 frozen_other_even_field_group=rest,frozen_other_gss_spill=spill,rest_exp_constant_K=K,rest_exp_constant_hessian=H,
 full_exterior_marks=79,local_field_degree=8,no_extra_weight=True),indent=2))
