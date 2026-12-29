from collections import defaultdict
from itertools import product
from fractions import Fraction as F
from math import comb, factorial
# even tuple sorted labels (a,b,color), odd tuple sorted labels, coefficients
colors=tuple(range(3))
def eps(a,b,c):
 if len({a,b,c})<3:return 0
 t=(a,b,c);return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
def clean(d):return {k:v for k,v in d.items() if v}
def add(*L):
 d=defaultdict(F)
 for w in L:
  for k,v in w.items():d[k]+=v
 return clean(d)
def sc(w,c):return clean({k:v*c for k,v in w.items()})
def mono(e=(),o=(),c=1):
 if len(set(o))!=len(o):return {}
 return { (tuple(sorted(e)),tuple(sorted(o))):F(c)*(-1)**sum(a>b for i,a in enumerate(o) for b in o[i+1:])}
def mul(a,b):return add(*(mono(e+f,o+p,v*w) for (e,o),v in a.items() for(f,p),w in b.items()))
def dot(U,V,evenV=False):
 return add(*(mono(e=(V+(a,),) if evenV else (),o=(U+(a,),) if evenV else (U+(a,),V+(a,))) for a in colors))
def tri(U,V,B):
 return add(*(mono(e=(B+(c,),),o=(U+(a,),V+(b,)),c=eps(a,b,c)) for a,b,c in product(colors,repeat=3)))
x=(1,0);y=(0,1);u=(2,0);z=(1,1);v=(0,2);zero=(0,0)
S=dot(x,y);C=add(dot(x,y,True),sc(dot(y,x,True),-1));SC=mul(S,C)
PA=add(tri(x,x,v),sc(tri(x,y,z),-2),tri(y,y,u))
PB=add(tri(x,v,x),sc(tri(x,z,y),-1),sc(tri(y,z,x),-1),tri(y,u,y))
PC=add(tri(u,v,zero),sc(tri(z,z,zero),-1))
def split(A):
 for i in range(A[0]+1):
  for j in range(A[1]+1):
   if i+j:yield (i,j),(A[0]-i,A[1]-j),comb(A[0],i)*comb(A[1],j)
def dg(t,odd):
 A=t[:2];a=t[2];terms=[]
 for B,C,k in split(A):
  if odd and C==zero:continue
  for i,j in product(colors,repeat=2):
   coef=F(k*eps(a,i,j),2 if odd else 1)
   if coef: terms.append(mono(e=() if odd else (C+(j,),),o=(B+(i,),C+(j,)) if odd else (B+(i,),),c=coef))
 return add(*terms)
def delta(P):
 terms=[]
 for(e,o),v in P.items():
  for k,t in enumerate(e):terms.append(sc(mul(mono(e=e[:k]+e[k+1:]),mul(dg(t,False),mono(o=o))),v))
  for k,t in enumerate(o):terms.append(sc(mul(mono(e=e,o=o[:k]),mul(dg(t,True),mono(o=o[k+1:]))),v*(-1)**k))
 return add(*terms)
def solve(cols,b):
 keys=sorted(set(b).union(*(set(c) for c in cols)))
 rows=[[c.get(k,0) for c in cols]+[b.get(k,0)] for k in keys]
 n=len(cols);p=0
 for j in range(n):
  i=next((i for i in range(p,len(rows)) if rows[i][j]),None)
  if i is None:continue
  rows[p],rows[i]=rows[i],rows[p];a=rows[p][j];rows[p]=[F(x,a) for x in rows[p]]
  for i in range(len(rows)):
   if i!=p and rows[i][j]:
    a=rows[i][j];rows[i]=[v-a*w for v,w in zip(rows[i],rows[p])]
  p+=1
 assert all(any(row[:-1]) or not row[-1] for row in rows)
 return p,rows[:p]

M1=add(tri(x,x,y),sc(tri(x,y,x),-1));M2=add(tri(x,y,y),sc(tri(y,y,x),-1))
N1=add(tri(x,z,zero),sc(tri(y,u,zero),-1));N2=add(tri(x,v,zero),sc(tri(y,z,zero),-1))
A1=add(dot(z,x,True),sc(dot(u,y,True),-1))
A2=add(dot(v,x,True),sc(dot(z,y,True),-1))
B1=add(dot(y,u,True),sc(dot(x,z,True),-1))
B2=add(dot(y,z,True),sc(dot(x,v,True),-1))
W1=add(dot(u,(1,2)),sc(dot(z,(2,1)),-2),dot(v,(3,0)))
W2=add(dot(u,(0,3)),sc(dot(z,(1,2)),-2),dot(v,(2,1)))
for m,n,a,b in [(M1,N1,A1,B1),(M2,N2,A2,B2)]:
 assert delta(a)==sc(add(m,n),-1) and delta(b)==add(m,n)
 assert not delta(add(m,n))
def raising(w):
 arr=[]
 for(e,o),c in w.items():
  for k,t in enumerate(e):
   if t[1]:arr.append(mono(e[:k]+((t[0]+1,t[1]-1,t[2]),)+e[k+1:],o,c*t[1]))
  for k,t in enumerate(o):
   if t[1]:arr.append(mono(e,o[:k]+((t[0]+1,t[1]-1,t[2]),)+o[k+1:],c*t[1]))
 return add(*arr)
def lowering(w):
 arr=[]
 for(e,o),c in w.items():
  for k,t in enumerate(e):
   if t[0]:arr.append(mono(e[:k]+((t[0]-1,t[1]+1,t[2]),)+e[k+1:],o,c*t[0]))
  for k,t in enumerate(o):
   if t[0]:arr.append(mono(e,o[:k]+((t[0]-1,t[1]+1,t[2]),)+o[k+1:],c*t[0]))
 return add(*arr)
def pairs(T):
 arr=[]
 for i in range(T[0]+1):
  for j in range(T[1]+1):
   a=(i,j);b=(T[0]-i,T[1]-j)
   if a!=zero and b!=zero and a<b:
    arr.append(dot(a,b))
 return arr
def rank(cols):return solve(cols,{})[0]
cols=pairs((3,2))
hi=pairs((4,1))
assert rank(cols)==len(cols) and rank(hi)==len(hi)
assert len(cols)-rank([raising(p) for p in cols])==1 and not raising(W1)
assert rank(cols+[W1])==len(cols) and W1
assert raising(W2)==W1 and lowering(W1)==W2 and not lowering(W2)
A=((),tuple(sorted(((0,1,0),(0,1,1),(3,0,2)))))
B=((),tuple(sorted(((0,1,0),(0,2,1),(2,0,2)))))
assert delta(W1).get(A,0)==2 and delta(W2).get(B,0)==-4
print('PASS exact M+N=delta B=-delta A, unique spin1/2 weight6 two-spin vector dim1 (highest weight basis size',len(cols),'raising rank',rank([raising(p) for p in cols]),')')
print('PASS delta W selected (2,-4), invariant 2A+B')
for aa,bb,cc,dd,want in [(-F(1,4),F(1,16),F(1,12),F(7,48),-F(1,8)),(-F(1,6),-F(1,8),F(1,6),F(1,24),-F(1,12))]:
 assert 2*(aa+cc)+(bb+dd)==want
print('partial held GF1/GF0 fails necessary exact-combination monitor -1/8,-1/12; formal 0')

def d(P,ix):
 arr=[]
 for(e,o),c in P.items():
  for k,t in enumerate(e):
   a=list(t);a[ix]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,c))
  for k,t in enumerate(o):
   a=list(t);a[ix]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],c))
 return add(*arr)
U=dot(y,(3,0));V=dot(x,(1,2))
Z112=sc(add(dot(y,u),sc(dot(x,z),2)),F(1,3))
Z111=dot(x,u)
assert U==add(sc(d(Z112,0),F(3,2)),sc(d(Z111,1),-F(1,2)),sc(d(d(S,0),0),-F(1,2)))
assert V==add(d(Z112,1),sc(d(d(S,0),1),F(1,3)))
Craw=add(sc(d(U,1),-F(1,3)),sc(d(V,0),-F(1,2)))
FE=lambda v:lowering(raising(v))
proj=add(Craw,sc(FE(Craw),-F(11,24)),sc(FE(FE(Craw)),F(1,24)))
assert proj==sc(W1,-F(1,4))
assert delta(proj).get(A,0)==-F(1,2)
print('PASS exact U,V derivative expressions and projected translation combination -W1/4')
