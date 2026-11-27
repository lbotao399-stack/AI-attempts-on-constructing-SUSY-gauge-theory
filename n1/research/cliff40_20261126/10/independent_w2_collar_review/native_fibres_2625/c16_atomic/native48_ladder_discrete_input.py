from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
from collections import Counter
T=[((4+i)%16,(6-i)%16,5,3) for i in range(16)]
S=[(q[0],q[1],7,q[3]) for q in T]
owner={q:(j,i) for j,V in enumerate([T,S]) for i,q in enumerate(V)}
O=sorted({o for q in T+S for o in neighbors(q)})
assert len(O)==176
M=R[0];seen=set(); hist=Counter()
print(len(O))
for o in O:
 V=[q for q in sorted(neighbors(o)) if q in owner]
 a,b=owner[V[0]]; c,d=owner[V[-1]]
 if a==c and b!=d and (d-b)%16!=1:
  b,d=d,b
 assert (a==c and (b==d or (d-b)%16==1)) or (a==0 and c==1 and b==d)
 hist[('rung' if a!=c else 'unary' if b==d else 'rail')]+=1
 print(a,b,c,d, end=' ')
 for q in sorted(neighbors(o)):
  e,orientation=edge(o,q)
  s=qsign(e[:4],e[4],0,1)
  angle=M.get(e,0)
  if e in M:seen.add(e)
  if owner.get(q)==(a,b): x=0
  elif owner.get(q)==(c,d): x=1
  else: x=2
  effective=angle if e[:4]==o else -angle
  print(x,s,effective,end=' ')
 print()
assert hist=={'rung':16,'unary':96,'rail':64} and len(seen)==6
