from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import factorial
import json
from native48_pilot import R
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
N=16
A={((4+i)%N,(6-i)%N,j,3) for i in range(N) for j in (5,7)}
O={x for q in A for x in neighbors(q)}
B={x for y in O for x in neighbors(y)}-A
V={x for y in B for x in neighbors(y)}-O
C1={x for y in V for x in neighbors(y)}-A-B
assert len(C1)==1504
row=R[0]
g=Counter();b=Counter();M=Counter()
p=(4,5,5,5)
assert p in V
U=sorted(C1&set(neighbors(p)));assert len(U)==5
live=0
with open('native48_orbit_shell_odd_input.txt','w') as wr:
 print(len(U),file=wr)
 for y in U:
  nn=[]
  for o in sorted(neighbors(y)):
   e,d=edge(y,o);sg=qsign(e[:4],e[4],0,1);ph=int(d*row.get(e,0));live+=ph!=0
   nn += [0 if o==p else 2,sg,ph]
  print(*nn,file=wr)
 z=[]
 for y in sorted(neighbors(p)):
  if y in C1:continue
  e,d=edge(p,y);sg=qsign(e[:4],e[4],0,1);ph=int(d*row.get(e,0));live+=ph!=0
  z+=[sg,ph]
 print(len(z)//2,*z,live,file=wr)

for y in C1:
 a=s=ss=0
 for o in neighbors(y):
  assert o not in O
  e,d=edge(y,o);p=qsign(e[:4],e[4],0,1);m=int(d*row.get(e,0))
  a+=p;s+=p*m;ss-=p*m*m
  if m:M['integrated_C1_incidence']+=1
 if y not in U:
  gg=a*a;g[gg]+=1;b[gg]+=2*(s*s+a*ss)
L0=Lss=0;rest=0
for o in product(range(N),repeat=4):
 if sum(o)%2==0 or o in O:continue
 for y in neighbors(o):
  if y in C1:continue
  e,d=edge(o,y);p=qsign(e[:4],e[4],0,1);m=int(d*row.get(e,0))
  if o!=(4,5,5,5):L0+=p;Lss-=p*m*m;rest+=1
  if m:M['explicit_outer_source']+=1
assert rest==248701 and sum(M.values())==79

print(json.dumps(dict(free_odd=(4,5,5,5),matching_even_fields=U,live_marks=live,rest_groups=g,rest_gss=b,rest_direct_k=L0,rest_direct_ss=Lss,all_source_marks=79),indent=2))
