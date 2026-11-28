from pathlib import Path
from itertools import product,combinations
from hashlib import sha256
import json
s=Path('e07_kl_two_source_link_holdout.py'); E={}
exec(s.read_text().split("base='e07_kl_b_extended")[0],E)
p=((0,1,0,0),2);r=((3,1,0,0),2);q=E['q'];x=E['xx'];b=E['b'];c=E['c']; e=((5,0,0,1),0)
tree=set(E['G']['tree'])
all={(y,j)for y in product(range(6),repeat=4)for j in range(4)}-tree-{q,x}
C=set()
for t in (2,3,4):
 for yy in product(range(6),repeat=3):
  v=(t,*yy)
  for j,k in combinations(range(4),2):
   a=E['plane'](j,k)
   for i in range(4): C.update(E['word'](v,a[i:]+a[:i]))
for t in (2,3):
 for yy in product(range(6),repeat=3): C.add(((t,*yy),0))
W=set().union(*(set(v)for *_,v in E['G']['pla'] if set(v)&{p,r,q,x}))
Q=all-C-E['B0']-W-{b,c,e}
print('n total, quiet, C reads, B0 reads, W excluded',len(all),len(Q),len(C&all),len(E['B0']&all),len(W&all))
def inc(v): 
 y,j=v;return y, y[:j]+((y[j]+1)%6,)+y[j+1:]
m={v:0 for v in product(range(6),repeat=4)}
for z in Q:
 for v in inc(z):m[v]+=1
print('quiet endpoint incidence',max(m.values()))
# Reference geometry fixes these links and opens them with independent physical,
# center-I chord caps. p,r,w and all other C/B0 readers held fixed for this artifact.
print('w and x separate',x not in Q,q not in Q)
out=dict(quiet=sorted(Q),max_degree=max(m.values()),native_geometry=sha256(s.read_bytes()).hexdigest(),counts=[len(all),len(Q),len(C&all),len(E['B0']&all),len(W&all)])
Path('e07_kl_wide_x_true_quiet_count.json').write_text(json.dumps(out)+'\n')
