from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from collections import Counter,defaultdict
import json
g=Path('e07_kl_two_source_link_holdout.py'); E={}
exec(g.read_text().split("base='e07_kl_b_extended")[0],E)
p=((0,1,0,0),2);r=((3,1,0,0),2);q=E['q'];x=E['xx'];b=E['b'];c=E['c'];e=((5,0,0,1),0)
tree=set(E['G']['tree']); A={(s,j)for s in product(range(6),repeat=4)for j in range(4)}-tree-{x,q}
T={((t,*s),0)for t in (2,3)for s in product(range(6),repeat=3)}
assert T<=tree
nh=lambda v:((v[0]+1)%6,*v[1:])
H=defaultdict(Counter); Hslot={}
for t in (2,3):
 for s in product(range(6),repeat=3):
  y=(t,*s);z=nh(y)
  for j,k in combinations(range(4),2):
   a=E['plane'](j,k); S=Counter()
   for u in (y,z):
    for v in range(4):
     w=E['word'](u,a[v:]+a[:v]); assert len(set(w))==4
     S.update(w)
   slot=(t,y,(j,k));Hslot[slot]=S
   for v,h in S.items():H[v][slot]=h
W=set().union(*(set(v)for *_,v in E['G']['pla'] if set(v)&{p,r,q,x}))
C=set(H); B=E['B0']; K={b,c,e}
# disjoint priority classes so totals auditable; p/r kept fixed.
X={}
for v in A:
 n='special_q_reparam' if v in K else 'frozen_p_r_centers' if v in {p,r} else 'magnetic_B0' if v in B else 'p_r_q_x_Wilson_neighbor' if v in W else 'bulk_clover' if v in C else 'quiet'
 X.setdefault(n,set()).add(v)
assert sum(map(len,X.values()))==3887
assert len(X['quiet'])==835
L=X['bulk_clover']
rdeg=Counter();edeg=Counter()
def end(v):
 y,j=v;return(y,y[:j]+((y[j]+1)%6,)+y[j+1:])
for v in L:
 s={q for t,y,j in H[v]for q in (y,nh(y))}
 rdeg.update(s);edeg.update(end(v))
C2=sum(h*h for v in L for h in H[v].values())
slot2=sum(sum(h for v,h in S.items()if v in L)**2 for S in Hslot.values())
out=dict(classes={k:len(v)for k,v in X.items()},rosters={k:sorted(v)for k,v in X.items()},dread=max(rdeg.values()),dendpoint=max(edeg.values()),Cprime_F_square_sum=C2,bulk_C_shift_F_square_coeff=slot2,native_model_sha=sha256(g.read_bytes()).hexdigest())
Path('e07_kl_wide_x_bulk_source_classes.json').write_text(json.dumps(out)+'\n')
print({k:v for k,v in out.items()if k!='rosters'})
