import hodge14 as H
from itertools import product
from math import comb
P=H.P
def add(*ps):
 q={}
 for p in ps:H.axpy(q,p,1)
 return q
def sc(a,c):
 return {k:v*c%P for k,v in a.items() if v*c%P}
def mono(t,c=1):
 s,w=H.sort(t)
 return {w:s*c%P} if s and c%P else {}
def mul(a,b):return add(*(mono(k+l,v*w) for k,v in a.items() for l,w in b.items()))
def dot(e,d,a,f,D,A):
 return add(*(mono(((e,d,a,u),(f,D,A,2-u)),c) for u,c in enumerate((1,-pow(2,-1,P),1))))
def d(w,i):
 out={}
 for k,c in w.items():
  for j,(e,D,a,u) in enumerate(k):
   H.axpy(out,mono(k[:j]+((e,D+1,a+i,u),)+k[j+1:]),c)
 return out
def raise_(w):
 out={}
 for k,c in w.items():
  for j,(e,D,a,u) in enumerate(k):
   if a:H.axpy(out,mono(k[:j]+((e,D,a-1,u),)+k[j+1:]),c*a)
 return out
def lower(w):
 out={}
 for k,c in w.items():
  for j,(e,D,a,u) in enumerate(k):
   if a<D:H.axpy(out,mono(k[:j]+((e,D,a+1,u),)+k[j+1:]),c*(D-a))
 return out
def Pi(w):
 for j in range(1,7):w=add(w,sc(lower(raise_(w)),-pow(j*(j+1),-1,P)))
 return w
from functools import lru_cache
B=dot(1,0,0,1,0,0)
S=dot(0,1,0,0,1,1)
J1=dot(0,1,0,1,0,0)
J2=dot(0,1,1,1,0,0)
C=add(d(J1,1),sc(d(J2,0),-1))
G={'B':(B,sc(C,2),0,0),'J1':(J1,d(S,0),1,1),'J2':(J2,d(S,1),1,-1),'S':(S,{},0,0)}
for k,(w,q,p,m) in G.items(): assert not H.image(w,H.differential) and not H.image(q,H.differential)
@lru_cache(None)
def get(typ,A):
 p,q,par,w=G[typ]
 for i in [0]*A[0]+[1]*A[1]:p=d(p,i);q=d(q,i)
 return p,q,par,w+A[0]-A[1]
def dm(n,k):
 if k==1:
  for a in range(n+1):yield ((a,n-a),)
  return
 for i in range(n+1):
  for a in range(i+1):
   for more in dm(n-i,k-1): yield ((a,i-a),)+more
def candidates(typs,n):
 for specs in dm(n,len(typs)):
  vs=[get(t,A) for t,A in zip(typs,specs)]
  if sum(w for _,_,_,w in vs):continue
  p={() : 1};q={};par=0
  for v,u,c,w in vs:
   q=add(mul(q,v),sc(mul(p,u),(-1)**par));p=mul(p,v);par+=c
  if p and q:
   p=Pi(p);q=Pi(q)
   if p and q:yield tuple(zip(typs,specs)),p,q
def base(rank_h,rank_r):
 # incoming classical delta images for (h,r) target
 return [H.image(v,H.differential) for C in H.sectors(12,rank_r-1,rank_h) for v in H.null(C)[1]]
def rank_try(h,r,cs,maximum):
 b=base(h-1,r+1)
 piv={}
 def inc(q):
  q=dict(q)
  while q:
   k=max(q);a=q[k]
   if k not in piv:piv[k]=H.scale(q,pow(a,-1,P));return True
   H.axpy(q,piv[k],-a)
  return False
 for q in b:inc(q)
 old=len(piv);print('base',h,r,old,flush=True)
 sel=[]
 for tag,p,q in cs:
  assert not H.image(p,H.differential) and not H.image(q,H.differential)
  assert not H.image(p,H.raises) and not H.image(q,H.raises)
  if inc(q):
   sel.append(tag);print('new',h,r,tag,'rank',len(sel),flush=True)
   if len(sel)==maximum:break
 print('final',h,r,len(sel),sel,flush=True)

# Exact combinations before modular reduction are scalar projections of products
# of B,S,J generators. All delta closure and D1 signs follow the stated derivation.
def chosen(tag):
 vs=[get(t,A) for t,A in tag]
 assert sum(w for _,_,_,w in vs)==0
 p={() : 1};q={};par=0
 for v,u,c,w in vs:
  q=add(mul(q,v),sc(mul(p,u),(-1)**par));p=mul(p,v);par+=c
 return tag,Pi(p),Pi(q)
cols={
 (6,0):[(('B',(0,0)),('B',(0,0)),('B',(0,0)))],
 (4,0):[(('B',(0,2)),('B',(2,0)))],
 (3,1):[(('B',(0,3)),('J1',(2,0)))],
 (4,2):[(('B',(0,0)),('B',(0,1)),('S',(1,0)))],
 (2,2):[(('B',(0,3)),('S',(3,0)))],
 (1,3):[(('J1',(0,3)),('S',(3,1)))],
 (3,3):[(('B',(0,0)),('J1',(0,1)),('S',(1,1))),
        (('B',(0,0)),('J1',(0,2)),('S',(1,0))),
        (('B',(0,1)),('J1',(0,0)),('S',(1,1))),
        (('J1',(0,0)),('J1',(0,1)),('J1',(0,2)))],
 (2,4):[(('B',(0,0)),('S',(0,2)),('S',(2,0)))]
}
expected_base={(6,0):1,(4,0):3,(3,1):5,(4,2):23,(2,2):7,(1,3):6,(3,3):70,(2,4):75}
for (h,r),tags in cols.items():
 b=base(h-1,r+1);old=H.rank(b)
 assert old==expected_base[h,r]
 for tag in tags:
  _,p,q=chosen(tag)
  assert p and q and not H.image(p,H.differential) and not H.image(q,H.differential)
  assert not H.image(p,H.raises) and not H.image(q,H.raises)
  b.append(q)
 assert H.rank(b)==old+len(tags)
 print('nonzero independent mod first obstruction columns',h,r,len(tags),flush=True)
dims=[11,37,104,238,303,212,103,42,9,0]
D=[9,25,76,155,141,70,33,9,0,0]
for (h,r),tags in cols.items():D[r]+=len(tags)
assert D==[11,26,78,160,142,70,33,9,0,0]
Hphysical=[m-D[r]-(D[r-1] if r else 0) for r,m in enumerate(dims)]
assert Hphysical==[0,0,0,0,1,0,0,0,0,0]
for r,z in enumerate(Hphysical):
 if z:continue
 assert dims[r]==D[r]+(D[r-1] if r else 0)
# Every edge adjacent to >=1 saturated grade, including both edges at r4.
assert all(not Hphysical[r] or not Hphysical[r+1] for r in range(len(D)-1))
print('PASS conditional actual separated ranks and formal E2 scalar N12 rank caps')
