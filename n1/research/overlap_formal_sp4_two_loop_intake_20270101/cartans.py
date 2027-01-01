import sys
from itertools import product
from math import comb
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_sp import times,jet_s,jet_j,rank
from functools import lru_cache
@lru_cache(None)
def gen(k,t,p,q):
 if k=='S': return jet_s(2,p,q)
 if k=='J': return jet_j(2,t,p,q)
 if k=='F':
  base={}
  for a in range(2):
   base[(((a,1,0),(a,0,1)),((a,0,0),(a,0,0)))]=1
  def diff(poly,axis):
   out={}
   for (gs,bs),c in poly.items():
    for side,word in enumerate((gs,bs)):
     for i,(a,m,n) in enumerate(word):
      w=list(word);w[i]=(a,m+(axis==0),n+(axis==1))
      if side==0 and len(set(w))<len(w):continue
      sign=(-1)**sum(w[ii]>w[jj] for jj in range(len(w)) for ii in range(jj)) if side==0 else 1
      k=(tuple(sorted(w)),bs) if side==0 else (gs,tuple(sorted(w)))
      out[k]=out.get(k,0)+sign*c
   return {k:c for k,c in out.items() if c}
  # sort initial ghost with sign
  base={(tuple(sorted(g)),b):(-1 if g[0]>g[1] else 1)*v for (g,b),v in base.items()}
  for _ in range(p):base=diff(base,0)
  for _ in range(q):base=diff(base,1)
  return base
 out={}
 for a in range(2):
  for i in range(p+1):
   for j in range(q+1):
    key=(),tuple(sorted(((a,i,j),(a,p-i,q-j))))
    out[key]=out.get(key,0)+comb(p,i)*comb(q,j)
 return out
def weight(k,t,p,q):
 if k=='F':return (p+3,q+3)
 return (p+(1 if k=='S' else 2 if k=='B' else 1+(t==0)),q+(1 if k=='S' else 2 if k=='B' else 1+(t==1)))
def rank_at(u,v,r):
 rows=[]
 patterns=[[('F',0)]+[('S',0)]*(r//2-1)]+[[('B',0)]+[('S',0)]*(r//2)] + [[('J',i),('J',j)]+[('S',0)]*(r//2-1) for i,j in product(range(2),repeat=2)]
 for types in patterns:
  def rec(idx,ru,rv,row,last):
   if idx==len(types):
    if (ru,rv)==(0,0) and row: rows.append(row)
    return
   k,t=types[idx]
   p0,q0=weight(k,t,0,0)
   for p in range(ru-p0+1):
    for q in range(rv-q0+1):
     index=(k,t,p,q)
     if last is not None and (k,t)==last[:2] and index<last:continue
     a=times(row,gen(*index))
     if a:rec(idx+1,ru-p0-p,rv-q0-q,a,index)
  rec(0,u,v,{((),()):1},None)
 return rank(rows),len(rows)
for r in (2,4):
 a,n=rank_at(6,6,r);b,m=rank_at(7,5,r)
 print(r,'raw',a,b,'scalar',a-b,'rows',n,m,flush=True)
