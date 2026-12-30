from itertools import product
from random import Random
from collections import Counter
rng=Random(165519)
G=list(product((-1,1),range(4))); identity=(1,0)
def mul(x,y):
 s,a=x;t,b=y
 if a==0:return(s*t,b)
 if b==0:return(s*t,a)
 if a==b:return(-s*t,0)
 return (s*t*(1 if (a,b) in ((1,2),(2,3),(3,1)) else -1),6-a-b)
def inv(x):return (x[0] if x[1]==0 else -x[0],x[1])
def prod3(a,b,c):return mul(mul(a,b),c)
count=Counter()
for N in range(1,6):
 n=2*N
 sites=list(product(range(n),repeat=4))
 coarse=list(product(range(N),repeat=4))
 def add(x,i):return tuple((a+(j==i))%n for j,a in enumerate(x))
 def root(x):return tuple(2*a+1 for a in x)
 def offset(x):return tuple((a-1)%2 for a in x)
 def tree(e):
  x,i=e; d=offset(x)
  return d[i]==0 and all(d[j]==0 for j in range(i+1,4))
 edges={(x,i) for x in sites for i in range(4)}
 first={(root(x),i) for x in coarse for i in range(4)}
 second={(add(root(x),i),i) for x in coarse for i in range(4)}
 T={e for e in edges if tree(e)}
 F=edges-second-T
 assert first<=T and not (T&second)
 assert len(T)==15*N**4 and len(F)==45*N**4 and len(second)==4*N**4
 count['tree_edges']+=len(T);count['free_edges']+=len(F)
 for _ in range(4):
  U={e:rng.choice(G) for e in edges}
  V={(x,i):mul(U[root(x),i],U[add(root(x),i),i]) for x in coarse for i in range(4)}
  def frame(x):
   d=offset(x); p=tuple((a-b)%n for a,b in zip(x,d)); w=identity
   for j in range(4):
    if d[j]:
     assert (p,j) in T
     w=mul(w,U[p,j]);p=add(p,j)
   assert p==x
   return w
  H={x:frame(x) for x in sites}
  assert all(H[root(x)]==identity for x in coarse)
  UF={(x,i):prod3(H[x],U[x,i],inv(H[add(x,i)])) for x,i in edges}
  assert all(UF[e]==identity for e in T)
  assert all(UF[add(root(x),i),i]==V[x,i] for x in coarse for i in range(4))
  for e in F:
   x,i=e
   assert prod3(inv(H[x]),UF[e],H[add(x,i)])==U[e]
   count['free_inverse']+=1
  def plaq(W,x,i,j):return mul(mul(W[x,i],W[add(x,i),j]),inv(mul(W[x,j],W[add(x,j),i])))
  for x in sites:
   for i in range(4):
    for j in range(i+1,4):
     a,b=plaq(U,x,i,j),plaq(UF,x,i,j)
     assert b==prod3(H[x],a,inv(H[x]))
     assert (a[0] if a[1]==0 else 0)==(b[0] if b[1]==0 else 0) # exact trace/2
     if H[x]==identity:assert b==a
     count['plaquettes']+=1
  count['fields']+=1
# conditional product Haar on Q8: each pair of fixed frames defines bijection on all free values.
mut=0
for a,b in product(G,repeat=2):
 image=[prod3(a,u,inv(b)) for u in G]
 assert set(image)==set(G) and len(set(image))==len(G)
 for u,v in zip(G,image):
  assert prod3(inv(a),v,b)==u
  mut+=prod3(a,v,inv(b))!=u
  count['local_haar']+=1
assert mut>0
print('PASS',dict(count),'wrong-inverse rejections',mut)
