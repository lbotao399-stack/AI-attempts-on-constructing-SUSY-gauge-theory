from itertools import product,combinations
from math import factorial
from fractions import Fraction as F

def subsets(r):
 for k in range(len(r)+1): yield from combinations(r,k)
def comps(nodes, supports):
 pending=set(nodes); out=[]
 while pending:
  v=min(pending); pending.remove(v); c={v}; q=[v]
  while q:
   a=q.pop()
   for b in list(pending):
    if supports[a]&supports[b]: pending.remove(b);c.add(b);q.append(b)
  out.append(tuple(sorted(c)))
 return tuple(sorted(out))

def selection(e,k,es,ks,a,b):
 res={}
 for m in product(range(3),repeat=len(e)):
  for sel in subsets(k):
   if any(ks[x]&ks[y] for x,y in combinations(sel,2)):continue
   scalar=F(1)
   for x,n in zip(e,m):scalar*=F(a[x]**n,factorial(n))
   for x in sel:scalar*=b[x]
   if not scalar:continue
   nodes=[('B',0,0),('Pr',0,0)]+[('E',x,i) for x,n in zip(e,m) for i in range(n)]+[('K',x,0) for x in sel]
   supp={('B',0,0):{0,1},('Pr',0,0):{3}}
   supp.update({v:es[v[1]] for v in nodes if v[0]=='E'})
   supp.update({v:ks[v[1]] for v in nodes if v[0]=='K'})
   ku=set().union(*(ks[x] for x in sel))
   key=(comps(nodes,supp),tuple(sorted(ku)))
   res[key]=res.get(key,0)+scalar
 return res
n=0
for ea,eb,ka,kb in product([set(s) for s in [(0,),(1,2),(2,3),(0,3)]],repeat=4):
 es={0:ea,1:eb,2:{0,1,2,3}};ks={0:ka,1:kb,2:{0,1,2,3}}
 a={0:2,1:-3,2:0};b={0:2,1:-1,2:0}
 assert selection([0,1],[0,1],es,ks,a,b)==selection([0,2,1],[0,2,1],es,ks,a,b)
 n+=1
print(n,'exact numbered optional record, graph, off-K-union and first factorial diagnostics; PASS')
