from itertools import product,combinations
from collections import Counter
from functools import lru_cache
n=4;d=4
def step(x,i,a=1):
 y=list(x);y[i]=(y[i]+a)%n;return tuple(y)
def is_tree(x,i):return x[i]%2==0 and all(x[j]%2==0 for j in range(i+1,d))
def is_cross_fixed(x,i):return x[i]%2==1 and all(x[j]%2==0 for j in range(d) if j!=i)
def kind(x,i):return 'tree' if is_tree(x,i) else 'fixed' if is_cross_fixed(x,i) else 'free'
@lru_cache(None)
def dep(x,i):
 if kind(x,i)!='free':return ()
 if x[i]%2==0:
  j=max(j for j in range(i+1,d) if x[j]%2)
  y=step(x,j,-1)
  return ((y,min(i,j),max(i,j)),)+dep(y,i)
 j=max(j for j in range(d) if j!=i and x[j]%2)
 y=step(x,j,-1)
 assert kind(step(y,i),j)=='tree'
 return dep(y,j)+((y,min(i,j),max(i,j)),)+dep(y,i)
free=[(x,i) for x in product(range(n),repeat=d) for i in range(d) if kind(x,i)=='free']
rows={e:dep(*e) for e in free}
inc=Counter(p for row in rows.values() for p in row)
m=max(map(len,rows.values()));k=max(inc.values())
# Wilson Hessian pair incidence sum using actual FREE link number in each plaquette
err=Counter();cnt=Counter()
for x in product(range(n),repeat=d):
 for i,j in combinations(range(d),2):
  es=[(x,i),(step(x,i),j),(step(x,j),i),(x,j)]
  fs=[e for e in es if kind(*e)=='free'];q=len(fs)
  cnt[q]+=1
  for e in fs:err[e]+=q-1
print('free',len(free),'max row',m,'max col',k,'product',m*k,'err max',max(err.values()),'plaquette free counts',cnt)
print('row hist',Counter(map(len,rows.values())),'col hist',Counter(inc.values()),'error hist',Counter(err.values()))
# Better row-sum of R^T R = max per plaquette sum over rows containing that plaquette of row length
rtr=Counter()
for row in rows.values():
 for p in row:rtr[p]+=len(row)
print('max R^T R row sum',max(rtr.values()))
# Weighted Schur comparison nonlinear Hessian error E_e upper; compute operator R^T diag(E) R row sum
weighted=Counter()
for e,row in rows.items():
 for p in row:weighted[p]+=err[e]*len(row)
print('max weighted row sum',max(weighted.values()),'margin for cutoff .001',1-.001*max(weighted.values()))
