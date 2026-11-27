from count import *
from collections import defaultdict
R=lambda x,i:i==0 and not tree(x,i) and (x[1]+x[2])%2==1
def P(x,i):
 a,b,z=x
 return i==1 and z<16 and not any(tree((a,b,z//4*4+d),i) for d in range(4))
def key(x):return (x[0],x[1],x[2]//4)
def tp(x):return 1 if x[2]%4 in (0,3) else 2
tab=Counter(); mixed=defaultdict(Counter); seen=defaultdict(list)
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  qs=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
  qp=[q for q in qs if P(*q)]; qr=[q for q in qs if R(*q)]
  o=sum(not tree(*q) and not P(*q) and not R(*q) for q in qs)
  if len(qp)==2 and key(qp[0][0])==key(qp[1][0]):
   z=sorted(q[0][2]%4 for q in qp);assert z[1]-z[0]==1 and not qr
   tab[o,0,0,1+int(z[0]==1)]+=1
  else:
   p=sum(tp(q[0])==1 for q in qp); c=len(qp)-p
   if qr:
    assert len(qr)==1
    mixed[qr[0]][o,p,c]+=1;seen[qr[0]].extend(key(q[0]) for q in qp)
   else:tab[o,p,c,0]+=1
assert all(len(ks)==len(set(ks)) for ks in seen.values())
rows=Counter(tuple(sorted(v.items())) for v in mixed.values())
nP=sum(P(x,i) for x in product(range(N),repeat=3) for i in range(3))//4
nU=2*N**3+1-len(mixed)-4*nP
if __name__=='__main__': print(nP,nU,len(mixed),tab,rows)
