from itertools import product
from collections import Counter
from math import factorial,comb
from functools import cache
from fractions import Fraction as Q
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
a=(4,6,5,3);b=(5,5,5,3);x=(4,5,5,3)
P={a,b};O=set(neighbors(a))|set(neighbors(b))
W=set(neighbors(a))&set(neighbors(b))
sig=lambda o,z:(lambda e:qsign(e[:4],e[4],0,1))(edge(o,z)[0])
assert len(O)==14 and x in W and sig(x,a)*sig(x,b)==-1
assert R[0][edge(x,a)[0]]==-1
assert all(sig(o,a)*sig(o,b)==1 for o in W-{x})
S={o:sorted((z,sig(o,z)) for z in set(neighbors(o))-P) for o in O}
import sys
h=int(sys.argv[1]);u=int(sys.argv[2]);sgn_a=-1
target={o:(h if o==x else 0) for o in W}
for z in (a,b):
 for i,o in enumerate(sorted(set(neighbors(z))-W)):
  target[o]=u*sig(o,z)*(sgn_a if z==a else 1)
vv=sorted(set().union(*({z for z,s in w} for w in S.values())))
E={z:[(o,s) for o,tab in S.items() for zz,s in tab if z==zz] for z in vv}
vv.sort(key=lambda z:(-len(E[z]),z));t=target.copy();A={};left={o:len(z) for o,z in S.items()}
def find(i):
 if i==len(vv):return True
 z=vv[i];J=E[z]
 for o,s in J:left[o]-=1
 for v in (-1,1):
  for o,s in J:t[o]-=s*v
  if all(abs(t[o])<=left[o] and (t[o]-left[o])%2==0 for o,s in J) and find(i+1):
   A[z]=v;return True
  for o,s in J:t[o]+=s*v
 for o,s in J:left[o]+=1
 return False
ok=find(0);print('feasible',h,u,ok,flush=True);
if not ok:sys.exit(1)
assert all(sum(s*A[z] for z,s in S[o])==target[o] for o in O)

print(json.dumps(dict(fields=sorted(target.items()),fixed=sorted(A.items()))))
