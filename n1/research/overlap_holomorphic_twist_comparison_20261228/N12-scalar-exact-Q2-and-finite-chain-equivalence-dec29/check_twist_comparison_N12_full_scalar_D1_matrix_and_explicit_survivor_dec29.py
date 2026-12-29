#!/usr/bin/env python3
# Exact rational cross-check of pinned existing First hodge14.py, no modular ranks.
from pathlib import Path
from hashlib import sha256
from sys import argv
p=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent.parent/'overlap_adjoint_20261205'/'reduced_differential_20261228'/'hodge14.py'
src=p.read_bytes()
assert sha256(src).hexdigest()=='249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462'
s=src.decode()
for a,b in [
 ('from sys import argv','from sys import argv\nfrom fractions import Fraction as F'),
 ('v=(A.get(i,0)+t)%P','v=A.get(i,F(0))+t'),
 ('return {x:y*t%P for x,y in A.items()}','return {x:y*t for x,y in A.items()}'),
 ('pow(a[j],-1,P)','F(1,a[j])'),
 ('pow(a[i],-1,P)','F(1,a[i])'),
 ('not any(y%P for y in comm.values())','not any(comm.values())')
]:
 assert s.count(a)==1
 s=s.replace(a,b)
assert '%P' not in s and ',-1,P)' not in s
ns={'__name__':'hodge_exact_rational'}
exec(s,ns)


from types import SimpleNamespace
from fractions import Fraction as F
H=SimpleNamespace(**ns)
from itertools import product
from math import comb
def add(*ps):
 q={}
 for p in ps:H.axpy(q,p,1)
 return q
def sc(a,c):
 return {k:v*c for k,v in a.items() if v*c}
def mono(t,c=1):
 s,w=H.sort(t)
 return {w:F(s*c)} if s and c else {}
def mul(a,b):return add(*(mono(k+l,v*w) for k,v in a.items() for l,w in b.items()))
def dot(e,d,a,f,D,A):
 return add(*(mono(((e,d,a,u),(f,D,A,2-u)),c) for u,c in enumerate((1,-F(1,2),1))))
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
 for j in range(1,7):w=add(w,sc(lower(raise_(w)),-F(1,j*(j+1))))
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

BASIS={(6, 0): [(('B', (0, 0)), ('B', (0, 0)), ('B', (0, 0)))], (4, 0): [(('B', (0, 2)), ('B', (2, 0)))], (5, 1): [(('B', (0, 0)), ('B', (0, 0)), ('J1', (0, 1)))], (3, 1): [(('B', (0, 2)), ('J1', (2, 1))), (('B', (0, 3)), ('J1', (2, 0)))], (2, 2): [(('B', (0, 3)), ('S', (3, 0))), (('J1', (0, 2)), ('J1', (2, 2)))], (4, 2): [(('B', (0, 0)), ('B', (0, 1)), ('S', (1, 0)))], (1, 3): [(('J1', (0, 3)), ('S', (3, 1))), (('J1', (0, 4)), ('S', (3, 0)))], (3, 3): [(('B', (0, 0)), ('J1', (0, 1)), ('S', (1, 1))), (('B', (0, 0)), ('J1', (0, 2)), ('S', (1, 0))), (('B', (0, 1)), ('J1', (0, 0)), ('S', (1, 1))), (('B', (0, 1)), ('J1', (0, 1)), ('S', (1, 0))), (('J1', (0, 0)), ('J1', (0, 1)), ('J1', (0, 2)))], (0, 4): [(('S', (0, 4)), ('S', (4, 0)))], (2, 4): [(('B', (0, 0)), ('S', (0, 2)), ('S', (2, 0))), (('B', (0, 1)), ('S', (0, 1)), ('S', (2, 0))), (('B', (0, 2)), ('S', (0, 0)), ('S', (2, 0))), (('J1', (0, 0)), ('J1', (0, 1)), ('S', (1, 2))), (('J1', (0, 0)), ('J1', (0, 2)), ('S', (1, 1))), (('J1', (0, 0)), ('J1', (0, 3)), ('S', (1, 0)))], (1, 5): [(('J1', (0, 1)), ('S', (0, 1)), ('S', (2, 1)))]}

def given(tag):
 vs=[get(t,A) for t,A in tag]
 assert sum(w for _,_,_,w in vs)==0
 p={() : F(1)};q={};par=0
 for v,u,c,w in vs:
  q=add(mul(q,v),sc(mul(p,u),(-1)**par));p=mul(p,v);par+=c
 return Pi(p),Pi(q)
def rankmod(A):
 p={};cols=[];m=1000003
 for j,a in enumerate(A):
  a={k:v.numerator*pow(v.denominator,-1,m)%m for k,v in a.items() if v};a={k:v for k,v in a.items() if v}
  while a:
   k=min(a);c=a[k]
   if k not in p:
    p[k]={i:v*pow(c,-1,m)%m for i,v in a.items()};cols.append(j);break
   for i,v in p[k].items():
    w=(a.get(i,0)-c*v)%m
    if w:a[i]=w
    else:a.pop(i,None)
 return list(p),cols
def solve_exact(A,B):
 rows,idx=rankmod(A);n=len(rows)
 assert n==len(idx)
 M=[[A[j].get(i,F(0)) for j in idx]+[b.get(i,F(0)) for b in B] for i in rows]
 for j in range(n):
  i=next(i for i in range(j,n) if M[i][j]);M[i],M[j]=M[j],M[i];z=M[j][j];M[j]=[v/z for v in M[j]]
  for i in range(n):
   if i==j or not M[i][j]:continue
   z=M[i][j];M[i]=[a-z*b for a,b in zip(M[i],M[j])]
 out=[]
 for j,b in enumerate(B):
  coeff=[F(0)]*len(A)
  for k,i in enumerate(idx):coeff[i]=M[k][n+j]
  assert not add(b,*(sc(A[i],-z) for i,z in enumerate(coeff) if z))
  out.append(coeff)
 return out
# exact basis and exact formal relative D1 matrix, full residual identity
C={k:[given(t) for t in tags]for k,tags in BASIS.items()}
MATRIX={}
for (h,r),rows in C.items():
 pcols=[x for x,q in rows]
 if not r:bcols=[]
 else:bcols=base(h,r)
 assert len(rankmod(bcols+pcols)[1])==len(rankmod(bcols)[1])+len(rows)
 for p,q in rows:
  assert p and not H.image(p,H.differential) and not H.image(q,H.differential)
  assert not H.image(p,H.raises) and not H.image(q,H.raises)
 target=C.get((h-1,r+1),[])
 qcols=[q for _,q in rows]
 bnext=base(h-1,r+1) if h else []
 # h=0 => Q1 zero
 assert h or not any(qcols)
 cols=[p for p,_ in target]
 coeff=solve_exact(bnext+cols,qcols)
 matrix=[v[-len(cols):] if cols else [] for v in coeff]; MATRIX[h,r]=matrix
 print('D1 matrix',h,r,'target h,r',h-1,r+1,'columns',matrix,flush=True)
print('PASS exact formal D1 on full 23-element scalar source basis')

# Exact small matrix verification, no numerical approximation.
def mv(columns,v): return [sum(c[i]*a for c,a in zip(columns,v)) for i in range(len(columns[0]))] if columns else []
def smallrank(cols):
 rows={}
 for c in cols:
  z={i:v for i,v in enumerate(c) if v}
  while z:
   k=min(z);a=z[k]
   if k not in rows:rows[k]={i:v/a for i,v in z.items()};break
   for j,w in rows[k].items():
    v=z.get(j,F(0))-a*w
    if v:z[j]=v
    else:z.pop(j,None)
 return len(rows)
for (h,r),cols in MATRIX.items():
 target=MATRIX.get((h-1,r+1),[])
 if target: assert all(not any(mv(target,c)) for c in cols)
assert sum(smallrank(c) for c in MATRIX.values())==11
P=[F(1),F(0),F(2),F(0),F(0),F(0)]
assert not any(mv(MATRIX[2,4],P))
assert smallrank(MATRIX[3,3])==4 and smallrank(MATRIX[3,3]+[P])==5
print('PASS exact D1^2, total rank11 and explicit survivor P1+2P3')
