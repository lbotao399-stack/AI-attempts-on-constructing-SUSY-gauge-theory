from count import *
from collections import defaultdict
R=lambda x,i:i==0 and not tree(x,i) and (x[1]+x[2])%2==1
P=lambda x,i:i==1 and not tree(x,i) and not tree((x[0],x[1],x[2]^1),i)
pkey=lambda x:(x[0],x[1],x[2]//2)
tab=Counter(); mixed=defaultdict(Counter); edges=defaultdict(list)
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  qs=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
  qp=[q for q in qs if P(*q)]; qr=[q for q in qs if R(*q)]
  floor=sum(not tree(*q) and not P(*q) and not R(*q) for q in qs)
  together=len(qp)==2 and pkey(qp[0][0])==pkey(qp[1][0])
  if qr:
   assert len(qr)==1 and not together
   mixed[qr[0]][floor,len(qp)]+=1
   edges[qr[0]].extend(pkey(q[0]) for q in qp)
  else:tab[floor,len(qp)-2*together,int(together)]+=1
assert all(len(keys)==len(set(keys)) for keys in edges.values())
rows=Counter(tuple(sorted(v.items())) for v in mixed.values())
nP=sum(P(x,i) for x in product(range(N),repeat=3) for i in range(3))//2
nU=2*N**3+1-len(mixed)-2*nP
if __name__=='__main__':
 print(nP,nU,len(mixed),tab,rows)
