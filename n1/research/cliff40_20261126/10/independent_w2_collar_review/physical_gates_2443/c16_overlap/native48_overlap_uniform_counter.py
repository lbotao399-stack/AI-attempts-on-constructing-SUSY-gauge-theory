from fractions import Fraction as Q
from native48_overlap_contract import N,Ds
from native48_polymer import nb
from native48_nonflat import qsign
import json
a=(0,0,0,0); b=(0,1,1,0); O=N(a)|N(b); S=N(a)&N(b)
A=sorted(N(a)-S); B=sorted(N(b)-S)
assert len(O)==14 and len(A)==len(B)==6
t=(0,0,0,2); special=(0,0,0,14)
U=[o for o in O if t in N(o)]; V=[o for o in O if special in N(o)]
assert len(U)==len(V)==1 and U[0] in A and V[0] in A and U[0]!=V[0]
setA=set(A)-set(U)-set(V)
target={o:(1 if j<2 else -1) for j,o in enumerate(sorted(setA))}
target.update({o:(1 if j<3 else -1) for j,o in enumerate(B)})
target.update({o:0 for o in set(S)|set(U)|set(V)})
cut={o:N(o)-{a,b,t,special} for o in O}
for o in O:
 for i,s in Ds:
  tail=o if s==1 else nb(o,i,-1)
  assert qsign(tail,i,0,1)==1
# Exact deterministic Boolean assignment for all fixed collinear spokes.
iv={u:[o for o in O if u in cut[o]] for u in set().union(*cut.values())}
left={o:len(U) for o,U in cut.items()}
todo=sorted(iv,key=lambda y:(-len(iv[y]),y)); A0={}
def fill(i):
 if i==len(todo):return True
 y=todo[i]; I=iv[y]
 for o in I:left[o]-=1
 for v in (-1,1):
  for o in I:target[o]-=v
  if all(abs(target[o])<=left[o] and (target[o]-left[o])%2==0 for o in I) and fill(i+1):
   A0[y]=v;return True
  for o in I:target[o]+=v
 for o in I:left[o]+=1
 return False
assert fill(0)
sum0={o:sum(A0[u] for u in cut[o]) for o in O}
assert set(sum0[o] for o in S|set(U)|set(V))=={0}
assert sorted(sum0[o] for o in setA)==[-1,-1,1,1]
assert sorted(sum0[o] for o in B)==[-1,-1,-1,1,1,1]
lb=Q(9,10)**5*Q(5,8)**2*Q(7,66)
assert lb>Q(1,50)
print(json.dumps(dict(pair=[a,b],changed=t,orthogonal_fixed=special,multiplicity=1,
 externals=[[y,A0[y]] for y in sorted(A0)],one_body_fields=[[o,sum0[o]] for o in sorted(O)],
 conditional_TV_lower=str(lb),uniform_TV_target='1/50'),indent=2))
