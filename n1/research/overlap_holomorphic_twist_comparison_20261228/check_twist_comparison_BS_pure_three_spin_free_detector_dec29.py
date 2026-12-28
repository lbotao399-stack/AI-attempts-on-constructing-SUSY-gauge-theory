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
print("PA/B/C sizes",list(map(len,[PA,PB,PC])),"SC",len(SC))
print("delta ranks",solve([delta(P) for P in [PA,PB,PC]],SC))
print("d PC",len(delta(PC)))
# ordinary scalar incoming r2,h0,j6.
r=add(dot((3,0),(0,3)),sc(dot((2,1),(1,2)),-3))
dr=delta(r)
print("scalar incoming size",len(r),"delta size",len(dr))
assert dr
# check scalar raising on r2/h0 and each P via raising of derivative indices.
def raise_(w):
 arr=[]
 for(e,o),v in w.items():
  for k,t in enumerate(e):
   if t[1]:
    a=(t[0]+1,t[1]-1,t[2])
    arr.append(mono(e[:k]+(a,)+e[k+1:],o,v*t[1]))
  for k,t in enumerate(o):
   if t[1]:
    a=(t[0]+1,t[1]-1,t[2])
    arr.append(mono(e,o[:k]+(a,)+o[k+1:],v*t[1]))
 return add(*arr)
assert all(not raise_(P) for P in [PA,PB,PC,r,SC])
print("PASS primitive/raising")
# first-positive pure BF shifted kernels with common normalization.
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def sumA(a):return sum(a)
def simp(i,j,u=0,v=0):
 z=F(0)
 for a in range(u+1):
  for b in range(v+1):
   m=i+a;n=j+b
   z+=(-1)**(a+b)*comb(u,a)*comb(v,b)*F(factorial(m)*factorial(n),factorial(m+n+2))
 return z
def splall(A):
 for i in range(A[0]+1):
  for j in range(A[1]+1):
   yield (i,j),(A[0]-i,A[1]-j),comb(A[0],i)*comb(A[1],j)
def q1mixed(P):
 # output normalized by g²/(32π²); one b and one c spoke.
 terms=[]
 for (ev,od),v in P.items():
  for a,A in enumerate(ev):
   for b,B in enumerate(od):
    ac,bc=A[2],B[2]
    e=ev[:a]+ev[a+1:];o=od[:b]+od[b+1:]
    sg=(-1)**b
    for d,f in product(colors,repeat=2):
     col=int(ac==bc and d==f)-int(ac==f and d==bc)
     if not col:continue
     for AD,AE,k in splall(A[:2]):
      for BD,BE,l in splall(B[:2]):
       # z1=(1-r1)p_D+r2 p_E; z2=r1 p_D+(1-r2)p_E
       m=simp(sumA(BD),sumA(AE),sumA(AD),sumA(BE))
       D=plus(AD,BD);E=plus(AE,BE)
       for i,j,zsg in [(x,y,1),(y,x,-1)]:
        terms.append(mono(e=e,o=(plus(D,i)+(d,),plus(E,j)+(f,))+o,
                          c=-sg*col*v*k*l*m*zsg))
 return add(*terms)
def m1Sb(Bfield):
 # output normalized by g/(32π²), S first, b-containing Bfield second.
 terms=[]
 for (ev,od),v in S.items():
  assert not ev
  for a,A in enumerate(od):
   Y=od[1-a]
   for (e2,o2),w in Bfield.items():
    for b,B in enumerate(e2):
     e=e2[:b]+e2[b+1:]
     for d in colors:
      col=eps(d,A[2],B[2])
      if not col:continue
      for AX,AY,k in splall(A[:2]):
       for BX,BY,l in splall(B[:2]):
        # z1=r1 p_X-r2 p_Y; z2=(1-r1)p_X+r2 p_Y
        m=simp(sumA(AX),sumA(AY)+sumA(BY),sumA(BX),0)
        sg=(-1)**(a+sumA(AY))
        X=plus(AX,BX);Y0=plus(Y[:2],plus(AY,BY))
        for i,j,zsg in [(x,y,1),(y,x,-1)]:
         terms.append(mono(e=e,o=(plus(X,i)+(d,),plus(Y0,j)+(Y[2],))+o2,
                           c=-sg*col*v*w*k*l*m*zsg))
 return add(*terms)
B=add(*(mono(e=(zero+(a,),zero+(a,))) for a in colors))
M=m1Sb(B)
assert M==sc(PC,-F(2,3))
# Check exact one-loop Leibniz identity, independent shifted kernels.
qbs=q1mixed(mul(S,B))
assert qbs==delta(M)
assert add(sc(SC,-2),qbs,sc(delta(M),-1))==sc(SC,-2)
print("m1(S,B) = -2/3 PC in g/(32pi²); Leibniz PASS")
P=add(sc(PA,-F(1,12)),sc(PB,-F(1,6)))
assert delta(P)==SC
MC=m1Sb(C);QP=q1mixed(P)
R=add(MC,QP)
print("sizes m1SC,Q1P,resid",len(MC),len(QP),len(R))
print("m1SC/dr",solve([dr],MC))
print("Q1P/dr",solve([dr],QP))
print("R/dr",solve([dr],R))
assert not delta(R)
print("PASS corrected BS")
K=add(PC,sc(PA,-F(1,2)),PB)
assert not delta(K)
QK=q1mixed(K)
print("K/delta-r, Q1K",len(K),solve([dr],QK))
assert not delta(QK)
print("PASS K")

L=add(dot(u,v,True),sc(dot(z,z,True),-2),dot(v,u,True))
print("L delta/K",solve([K],delta(L))); print("q1 L/R",solve([r],q1mixed(L)))
assert not raise_(L)

# Scalar invariants: simultaneous spin raising and two Cartesian adjoint generators.
from itertools import combinations,combinations_with_replacement
def colrot(w,axis):
 arr=[]
 for (e,o),v in w.items():
  for isodd,seq in [(False,e),(True,o)]:
   for k,t in enumerate(seq):
    for b in colors:
     sg=eps(axis,t[2],b)
     if not sg:continue
     new=seq[:k]+(t[:2]+(b,),)+seq[k+1:]
     arr.append(mono(e if isodd else new,new if isodd else o,v*sg))
 return add(*arr)
def degreechoose(al,r,j,repeat,start=0):
 if not r:
  yield ();return
 for i in range(start,len(al)):
  t=al[i];d=sum(t[:2])
  if d>j:break
  for z in degreechoose(al,r-1,j-d,repeat,i if repeat else i+1):yield (t,)+z
def invbasis(h,r,j):
 if j<r:return []
 al=[(i,d-i,c) for d in range(j+1) for i in range(d+1) for c in colors]
 evs=[(sum(t[0]+t[1] for t in e),sum(t[0]-t[1] for t in e),e) for e in degreechoose(al,h,j-r,True) if sum(t[0]+t[1] for t in e)<=j-r]
 od=defaultdict(list)
 for o in degreechoose([t for t in al if t[:2]!=zero],r,j,False):
  d=sum(t[0]+t[1] for t in o)
  if d<=j:od[d,sum(t[0]-t[1] for t in o)].append(o)
 # sparse column elimination, retain preimage for null vectors.
 piv={};out=[]
 for d,m,e in evs:
  for o in od[j-d,-m]:
   w=mono(e,o);col={}
   for a,v in enumerate([raise_(w),colrot(w,0),colrot(w,1)]):
    col.update({(a,k):c for k,c in v.items()})
   while col:
    k=min(col);c=col[k]
    if k not in piv:
     piv[k]=sc(col,1/c),sc(w,1/c);break
    v,u=piv[k];col=add(col,sc(v,-c));w=add(w,sc(u,-c))
   else:out.append(w)
 return out
def rank(cols):
 piv={}
 for col in cols:
  while col:
   k=min(col);c=col[k]
   if k not in piv:piv[k]=sc(col,1/c);break
   col=add(col,sc(piv[k],-c))
 return len(piv)
expected={(0,2):(1,1),(0,3):(1,0),(0,5):(1,1),(0,6):(1,0),(1,1):(1,1),(1,2):(3,2),(1,3):(2,0),(2,1):(1,1),(2,2):(2,0)}
print("full scalar rank table N=6 (h,r;dim,rank δ)")
for h in range(4):
 for rr in range(0,7):
  j=6-2*h
  if rr>j:continue
  V=invbasis(h,rr,j)
  rnk=rank([delta(w) for w in V]); assert (len(V),rnk)==expected.get((h,rr),(0,0))
  assert all(not delta(delta(w)) for w in V)
  print(h,rr,len(V),rnk,flush=True)
  if (h,rr)==(2,2): assert rank([delta(w) for w in invbasis(2,1,2)]+[mul(B,S)])==2
assert delta(L)==sc(K,-2)
assert q1mixed(L)==sc(r,-F(1,3))
assert MC==sc(dr,-F(1,24)) and not QP and QK==sc(dr,-F(1,6))
print('PASS full scalar ranks and corrected K boundary; unique BS class')

def plane(poly,ts,ss):
 vals=defaultdict(F)
 for (e,o),c in poly.items():
  assert not e
  a=tuple(t[2] for t in o)
  if len(set(a))!=len(a):continue
  sg=(-1)**sum(a[i]>a[j] for i in range(len(a)) for j in range(i+1,len(a)))
  val=c*sg
  for i,j,k in o:
   val*=ts[k][0]**i*ts[k][1]**j*ss[k]**(i+j-1)
  vals[tuple(sorted(a))]+=val
 return clean(vals)
t=[(1,1),(1,2),(2,1)]
print(plane(dr,t,[z[0] for z in t]))

assert plane(dr,t,[z[0] for z in t])=={(0,1,2):F(-84)}
print('PASS real future-null pure-three-spin detector; exact amplitude -84')
