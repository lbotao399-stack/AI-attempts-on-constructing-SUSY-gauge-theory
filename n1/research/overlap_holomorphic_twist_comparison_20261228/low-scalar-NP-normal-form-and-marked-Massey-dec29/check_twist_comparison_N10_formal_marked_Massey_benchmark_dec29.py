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


def q1bb(P):
 terms=[]
 for (ev,od),val in P.items():
  for a,A in enumerate(ev):
   for b,Bb in enumerate(ev):
    if a==b:continue
    e=tuple(t for k,t in enumerate(ev) if k not in (a,b)); ac,bc=A[2],Bb[2]
    for d,f in product(colors,repeat=2):
     col=int(ac==bc and d==f)-int(ac==f and d==bc)
     if not col:continue
     for AD,AE,k in splall(A[:2]):
      for BD,BE,l in splall(Bb[:2]):
       m=simp(sumA(BD),sumA(AE),sumA(AD),sumA(BE))
       D=plus(AD,BD);E=plus(AE,BE)
       for i,j,zsg in [(x,y,1),(y,x,-1)]:
        terms.append(mono(e=e+(plus(D,i)+(d,),),o=(plus(E,j)+(f,),)+od,c=col*val*k*l*m*zsg))
 return add(*terms)
def q1(P):return add(q1bb(P),q1mixed(P))
assert q1(B)==sc(C,-2)

from functools import lru_cache
orig1=q1mixed;origbb=q1bb
@lru_cache(None)
def pair(aa,bb,mixed):
 # unit ordered pair, one b and one c, or ordered two b
 A=aa;B0=bb;ac,bc=A[2],B0[2];terms=[]
 for d,f in product(colors,repeat=2):
  col=int(ac==bc and d==f)-int(ac==f and d==bc)
  if not col:continue
  for AD,AE,k in splall(A[:2]):
   for BD,BE,l in splall(B0[:2]):
    m=simp(sumA(BD),sumA(AE),sumA(AD),sumA(BE))
    D=plus(AD,BD);E=plus(AE,BE)
    for i,j,zsg in [(x,y,1),(y,x,-1)]:
     if mixed: terms.append(mono(o=(plus(D,i)+(d,),plus(E,j)+(f,)),c=-col*k*l*m*zsg))
     else: terms.append(mono(e=(plus(D,i)+(d,),),o=(plus(E,j)+(f,),),c=col*k*l*m*zsg))
 return add(*terms)
def q1fast(P):
 terms=[]
 for (ev,od),v in P.items():
  for a,A in enumerate(ev):
   e=ev[:a]+ev[a+1:]
   for b,B0 in enumerate(od):
    terms.append(sc(mul(pair(A,B0,True),mono(e,od[:b]+od[b+1:])),v*(-1)**b))
   for b,B0 in enumerate(ev):
    if a!=b:
     ee=tuple(t for i,t in enumerate(ev) if i not in (a,b))
     terms.append(sc(mul(pair(A,B0,False),mono(ee,od)),v))
 return add(*terms)
assert all(q1fast(w)==q1(w) for w in [B,P,PA,PB,PC,SC,mul(B,S)])

@lru_cache(None)
def dg_cache(t,odd): return dg(t,odd)
def dfast(P):
 d=defaultdict(F)
 for (e,o),v in P.items():
  for k,t in enumerate(e):
   for (a,b),c in dg_cache(t,False).items():
    for key,z in mono(e=e[:k]+e[k+1:]+a,o=b+o,c=v*c).items(): d[key]+=z
  for k,t in enumerate(o):
   for (a,b),c in dg_cache(t,True).items():
    for key,z in mono(e=e+a,o=o[:k]+b+o[k+1:],c=v*c*(-1)**k).items():d[key]+=z
 return clean(d)
assert all(dfast(w)==delta(w) for w in [B,P,PA,PB,PC,SC,mul(B,S)])
delta=dfast
def qfast(P):
 d=defaultdict(F)
 for (ev,od),v in P.items():
  for a,A in enumerate(ev):
   e=ev[:a]+ev[a+1:]
   for b,B0 in enumerate(od):
    for (x,y),c in pair(A,B0,True).items():
     for key,z in mono(e=x+e,o=y+od[:b]+od[b+1:],c=v*c*(-1)**b).items():d[key]+=z
   for b,B0 in enumerate(ev):
    if a!=b:
     ee=tuple(t for i,t in enumerate(ev) if i not in (a,b))
     for (x,y),c in pair(A,B0,False).items():
      for key,z in mono(e=x+ee,o=y+od,c=v*c).items():d[key]+=z
 return clean(d)
assert all(qfast(w)==q1(w) for w in [B,P,PA,PB,PC,SC,mul(B,S)])
def rmod(A):
 p={};pivcols=[];nonp=[]
 m=1000003
 for j,a in enumerate(A):
  a={k:v.numerator*pow(v.denominator,-1,m)%m for k,v in a.items()};a={k:v for k,v in a.items() if v}
  while a:
   k=min(a);c=a[k]
   if k not in p:
    q=pow(c,-1,m);p[k]={i:q*v%m for i,v in a.items()};pivcols.append(j);break
   for i,v in p[k].items():
    w=(a.get(i,0)-c*v)%m
    if w:a[i]=w
    else:a.pop(i,None)
  else:nonp.append(j)
 return list(p),pivcols,nonp

def d(P,ix):
 arr=[]
 for(e,o),c in P.items():
  for k,t in enumerate(e):
   a=list(t);a[ix]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,c))
  for k,t in enumerate(o):
   a=list(t);a[ix]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],c))
 return add(*arr)
def lowering(w):
 arr=[]
 for(e,o),c in w.items():
  for k,t in enumerate(e):
   if t[0]:arr.append(mono(e[:k]+((t[0]-1,t[1]+1,t[2]),)+e[k+1:],o,c*t[0]))
  for k,t in enumerate(o):
   if t[0]:arr.append(mono(e,o[:k]+((t[0]-1,t[1]+1,t[2]),)+o[k+1:],c*t[0]))
 return add(*arr)
def Pi(w,maxs):
 for j in range(1,maxs+1):w=add(w,sc(lowering(raise_(w)),F(-1,j*(j+1))))
 return w
def dA(w,A):
 for i in [0]*A[0]+[1]*A[1]:w=d(w,i)
 return w


def rp(A):
 piv={};null=[]
 for n,col in enumerate(A):
  u={n:F(1)}
  while col:
   k=min(col);c=col[k]
   if k not in piv:piv[k]=(sc(col,1/c),sc(u,1/c));break
   v,w=piv[k];col=add(col,sc(v,-c));u=add(u,sc(w,-c))
  else:null.append(u)
 return piv,null
def reduce(w,piv):
 while True:
  k=next((i for i in sorted(w) if i in piv),None)
  if k is None:return w
  w=add(w,sc(piv[k][0],-w[k]))
def H(h,r):
 V=R[h,r]
 p,_=rp([delta(w) for w in R[h,r-1]])
 _,null=rp([delta(w) for w in V])
 c=[reduce(add(*(sc(V[i],v) for i,v in u.items())),p) for u in null]
 p2,_=rp(c)
 return [w for w,u in p2.values()]

# δ Z=S² pure c primitive.
zbase=invbasis(0,3,4);assert len(zbase)==1
z=zbase[0];target=mul(S,S)
# exact nonzero coefficient from first pivot.
dZ=delta(z);k=next(iter(dZ));Z=sc(z,target[k]/dZ[k]);assert delta(Z)==target
Y0=mul(B,S)
Y1=add(sc(P,2),sc(M,-1))
assert not add(delta(Y1),qfast(Y0))
U0=mul(B,Z);assert delta(U0)==mul(S,Y0)
def m1pure(A,Bf):
 # normalized f=-eps, primary one-loop product /t, pure c first input.
 D=defaultdict(F)
 for (e0,o0),v in A.items():
  assert not e0
  for a,A0 in enumerate(o0):
   residual=mono(o=o0[:a]+o0[a+1:])
   for (e,o),w in Bf.items():
    for b,B0 in enumerate(e):
     ee=e[:b]+e[b+1:]
     for d0 in colors:
      col=eps(d0,A0[2],B0[2])
      if not col:continue
      for AX,AY,k in splall(A0[:2]):
       for BX,BY,l in splall(B0[:2]):
        z=simp(sumA(AX),sumA(AY)+sumA(BY),sumA(BX),0)
        sg=(-1)**(a+sumA(AY))
        X0=plus(AX,BX)
        for i,j,zz in [(x,y,1),(y,x,-1)]:
         rest=dA(residual,plus(plus(AY,BY),j))
         for (_,oA),ww in rest.items():
          for key,c in mono(e=ee,o=(plus(X0,i)+(d0,),)+oA+o,c=sg*col*v*w*k*l*z*zz*ww).items():D[key]+=c
 return clean(D)
assert m1pure(S,B)==sc(M,-1)
R1=add(mul(S,Y1),m1pure(S,Y0),sc(qfast(U0),-1))
assert not delta(R1)
V=invbasis(1,3,6);assert len(V)==11
# exact full rank small solve via existing helper rp with preimage coefficients
piv,nn=rp([delta(w) for w in V])
def lift(B):
 u={};B=dict(B)
 while B:
  k=min(B);v=B[k];assert k in piv
  w,z=piv[k];B=add(B,sc(w,-v));u=add(u,sc(z,v))
 return add(*(sc(V[j],v) for j,v in u.items()))
U1=lift(R1);assert delta(U1)==R1
Wbase=add(mul(S,U1),sc(mul(Z,Y1),-1),m1pure(S,U0),sc(m1pure(Z,Y0),-1))
print('Z,Y1,U1,Wbase sizes',*[len(w)for w in (Z,Y1,U1,Wbase)],'dWbase',len(delta(Wbase)),flush=True)
def cartan(w):return {k:v for k,v in w.items() if all(t[2]==0 for t in k[0]+k[1])}
print('Wbase axis',cartan(Wbase),flush=True)
# Leading two-mark triangle kernel, raw normalization candidate +1 (test overall sign/factor separately).
# physical edge A->D, z13=z23=0, exponent −r1λ_A z12+r2λ_D z12.
# Contracted input at A derivative factor r1 p_A−r2 p_D, D opposite.
def htriangle(A,D):
 out=defaultdict(F)
 for (ae,ao),v in A.items():
  for (de,do),w in D.items():
   pairs=[]
   for i,a in enumerate(ao):
    for j,d0 in enumerate(de):
     if a[2]==d0[2]:
      pairs.append((a,d0,ae,ao[:i]+ao[i+1:],de[:j]+de[j+1:],do,(-1)**i))
   for i,a in enumerate(ae):
    for j,d0 in enumerate(do):
     if a[2]==d0[2]:
      pairs.append((a,d0,ae[:i]+ae[i+1:],ao,de,do[:j]+do[j+1:],(-1)**(len(ao)+j)))
   for a,d0,eA,oA,eD,oD,sg in pairs:
    for AA,AD,k in splall(a[:2]):
     for DA,DD,l in splall(d0[:2]):
      # (r1 p_A−r2 p_D)^A (-r1 p_A+r2 p_D)^D
      m=simp(sumA(AA)+sumA(DA),sumA(AD)+sumA(DD))
      z=(-1)**(sumA(AD)+sumA(DA))*sg*k*l*m*v*w
      for i,j,zz in [(x,y,1),(y,x,-1)]:
       pa=dA(mono(eA,oA),plus(plus(AA,DA),i))
       pd=dA(mono(eD,oD),plus(plus(AD,DD),j))
       for key,c in mul(pa,pd).items():out[key]+=z*zz*c
 return clean(out)

def pmul(a,b):
 o=defaultdict(int)
 for x,c in a.items():
  for y,d in b.items():o[tuple(i+j for i,j in zip(x,y))]+=c*d
 return {k:v for k,v in o.items() if v}
def padd(*a):
 o=defaultdict(int)
 for w in a:
  for k,v in w.items():o[k]+=v
 return {k:v for k,v in o.items() if v}
def psc(a,c):return {k:v*c for k,v in a.items() if v*c}
one={(0,0,0,0):1}
r1={(1,0,0,0):1};r2={(0,1,0,0):1};r3={(0,0,1,0):1};r4={(0,0,0,1):1}
a1=padd(one,psc(r1,-1),pmul(pmul(r1,padd(one,psc(r3,-1))),padd(one,psc(r2,-1))))
a2=pmul(pmul(r1,padd(one,psc(r3,-1))),r2);a3=pmul(r1,r3)
b1=pmul(r4,padd(one,psc(r2,-1)));b2=pmul(r4,r2);b3=padd(one,psc(r4,-1))
assert padd(a1,a2,a3)==one and padd(b1,b2,b3)==one
@lru_cache(None)
def pw(i,j,n):
 a=(a1,b1,a2,b2,a3,b3)[2*i+j];o=one
 for _ in range(n):o=pmul(o,a)
 return o
@lru_cache(None)
def moment(k):
 z=pmul(r1,pmul(r2,r4))
 for i in range(3):
  for j in range(2):z=pmul(z,pw(i,j,k[2*i+j]))
 return sum(F(c*factorial(n)*factorial(m),(a+1)*(b+1)*factorial(n+m+2))for (a,b,n,m),c in z.items())
assert moment((0,)*6)==F(1,24)
@lru_cache(None)
def col2(A,B,C,D,E):
 return sum(eps(A,D,R)*eps(B,R,T)*eps(C,T,E)for R,T in product(colors,repeat=2))
@lru_cache(None)
def triple(aa,bb,cc):
 # input ordering already specified, output two c. No odd deletion sign in this pair kernel.
 from itertools import product
 terms=defaultdict(F)
 for d,e in product(colors,repeat=2):
  col=col2(aa[2],bb[2],cc[2],d,e)
  if not col:continue
  for AD,AE,k in splall(aa[:2]):
   for BD,BE,l in splall(bb[:2]):
    for CD,CE,m in splall(cc[:2]):
     z=moment(tuple(map(sumA,(AD,AE,BD,BE,CD,CE))))
     D=plus(plus(AD,BD),CD);E=plus(plus(AE,BE),CE)
     for j,sg in [(0,1),(1,-2),(2,1)]:
      for key,v in mono(o=(plus(D,(2-j,j))+(d,),plus(E,(j,2-j))+(e,)),c=-F(1,2)*col*k*l*m*z*sg).items():terms[key]+=v
 return clean(terms)
def q2(P):
 from itertools import permutations
 terms=defaultdict(F)
 for (e,o),v in P.items():
  assert len(e)==2
  for k,t in enumerate(o):
   for A,B,C in permutations(e+(t,)):
    # permutations of exactly 3 slots, including equal b labels as distinct occurrences
    for (ee,oo),w in triple(A,B,C).items():
     for key,z in mono(e=ee,o=oo+o[:k]+o[k+1:],c=v*w*(-1)**k).items():terms[key]+=z
 return clean(terms)

def Q2bar(w):return sc(q2(w),-1)
# exact one-loop triangle moments factored as arbitrary polynomial weights for m2.
def integrate(p,simplex=(2,3)):
 assert simplex==(2,3) or simplex==(1,3)
 z=F(0)
 for ex,c in p.items():
  a,b=ex[simplex[0]],ex[simplex[1]]
  rem=[ex[i] for i in range(4)if i not in simplex]
  z+=F(c*factorial(a)*factorial(b),(rem[0]+1)*(rem[1]+1)*factorial(a+b+2))
 return z
# Eq-product2A fan: independent r1,r3, simplex r2,r4.
fa=pmul(r1,padd(one,psc(r2,-1)));fb=psc(pmul(r2,r3),-1)
fc=psc(pmul(r4,r1),-1);fd=pmul(r3,padd(one,psc(r4,-1)))
fan_weight=psc(pmul(pmul(r1,r3),padd(one,psc(r2,-1),psc(r4,-1))),-1)
# Gamma_B: independent r1,r2, simplex r3,r4
ba=pmul(r1,r3);bb=psc(r4,-1);Bweight=pmul(pmul(r1,r2),r4)
def ppow(p,n):
 q=one
 for _ in range(n):q=pmul(q,p)
 return q
def m2fanSY(Bfield):
 T=defaultdict(F)
 for (ee,aa),v in S.items():
  assert not ee and len(aa)==2
  for i,j in [(0,1),(1,0)]:
   A,Av=aa[i],aa[j];sg=-1 if i<j else 1
   for (ev,od),w in Bfield.items():
    assert len(ev)==2 and all(t[:2]==zero for t in ev)
    for bi,bj in [(0,1),(1,0)]:
     B0,Bv=ev[bi],ev[bj]
     for x0,u0 in product(colors,repeat=2):
      co=eps(x0,A[2],B0[2])*eps(u0,Av[2],Bv[2])
      if not co:continue
      for AD,AE,k in splall(A[:2]):
       for VD,VE,l in splall(Av[:2]):
        wt=fan_weight
        for pol,powr in [(fa,sumA(AD)),(fb,sumA(AE)),(fc,sumA(VD)),(fd,sumA(VE))]:wt=pmul(wt,ppow(pol,powr))
        mom=integrate(wt,(1,3))
        for m,f in [(0,1),(1,-2),(2,1)]:
         for key,z in mono(o=(plus(plus(AD,VD),(2-m,m))+(x0,),plus(plus(AE,VE),(m,2-m))+(u0,))+od,c=F(1,2)*sg*co*v*w*k*l*mom*f).items():T[key]+=z
 return clean(T)
def m2BSY(Bfield):
 T=defaultdict(F)
 for (ee,aa),v in S.items():
  for i,A in enumerate(aa):
   remain=aa[1-i]
   for (ev,od),w in Bfield.items():
    for bi,bj in [(0,1),(1,0)]:
     B0,Bv=ev[bi],ev[bj]
     for x0 in colors:
      co=sum(eps(x0,B0[2],r)*eps(r,A[2],Bv[2])for r in colors)
      if not co:continue
      for AX,AY,k in splall(A[:2]):
       mom=integrate(pmul(Bweight,pmul(ppow(ba,sumA(AX)),ppow(bb,sumA(AY)))))
       for m,f in [(0,1),(1,-2),(2,1)]:
        for key,z in mono(o=(plus(AX,(2-m,m))+(x0,),plus(plus(remain[:2],AY),(m,2-m))+(remain[2],))+od,c=-(-1)**i*co*v*w*k*mom*f).items():T[key]+=z
 return clean(T)
M2fan=m2fanSY(Y0);M2B=m2BSY(Y0)
print('m2fan,B sizes',len(M2fan),len(M2B),'delta',len(delta(M2fan)),len(delta(M2B)),flush=True)
# δm2 must exactly equal this known primary Q2/Q1 variation.
need=add(mul(S,Q2bar(Y0)),m1pure(S,qfast(Y0)),sc(Q2bar(mul(S,Y0)),-1),sc(qfast(m1pure(S,Y0)),-1))
print('m2 required delta size',len(need),flush=True)
# Two independent left Berezin groups Θ1Θ2 integrate with minus sign.
# Fan candidate includes every other sign; ΓB coefficient is already primary.
m2=add(sc(M2fan,-1),M2B)
assert len(M2fan)==18 and len(M2B)==18 and delta(m2)==need
RY=add(Q2bar(Y0),qfast(Y1));assert not delta(RY)
VY=invbasis(0,2,6);assert len(VY)==1
Y2=sc(VY[0],next(iter(sc(RY,-1).values()))/delta(VY[0])[next(iter(sc(RY,-1)))]) if RY else {}
assert len(Y2)==6 and not add(delta(Y2),RY) and not qfast(Y2)
print('Y2 size',len(Y2),flush=True)
RU=add(mul(S,Y2),m1pure(S,Y1),m2,sc(qfast(U1),-1),sc(Q2bar(U0),-1))
assert not delta(RU)
print('RU size',len(RU),flush=True)
# solve RU = δU2 + Q1bar W, W an ordinary cycle at h1,r3 N8
V=invbasis(1,3,6);pp,nn=rp([delta(v) for v in V])
cycles=[add(*(sc(V[j],z) for j,z in u.items()))for u in nn]
V0=invbasis(0,3,8)
cols=[delta(v) for v in V0]+[qfast(w) for w in cycles]
piv,nn=rp(cols)
def coords(B):
 u={};B=dict(B)
 while B:
  k=min(B);v=B[k];assert k in piv
  w,z=piv[k];B=add(B,sc(w,-v));u=add(u,sc(z,v))
 return u
co=coords(RU)
U2=add(*(sc(V0[j],v) for j,v in co.items() if j<len(V0)))
adjust=add(*(sc(cycles[j-len(V0)],v) for j,v in co.items() if j>=len(V0)))
U1new=add(U1,adjust)
assert not delta(adjust)
assert not add(RU,sc(delta(U2),-1),sc(qfast(adjust),-1))
assert not qfast(U2)
print('U1 adjust,U2',len(adjust),len(U2),'coords',co,flush=True)
h1=mul(htriangle(S,Y0),S);h2=htriangle(Y0,mul(S,S))
# Primary n0 common-root + two even commutation homotopies, scalar and aux/jet signs.
assert not add(delta(Wbase),sc(delta(h1),2),delta(h2))
W=add(Wbase,mul(S,adjust),sc(h1,2),h2)
assert not delta(W)
Xaxis=mono(e=((0,0,0),),o=((1,0,0),(0,1,0),(2,0,0),(1,1,0),(0,2,0)))
key=next(iter(Xaxis));ratio=cartan(W).get(key,0)/Xaxis[key]
assert ratio==F(15,4) and cartan(W)==sc(Xaxis,ratio)
print('full U primitive through all t, leading Massey candidate W size',len(W),'axis ratio',ratio,flush=True)
J1=dot((1,0),zero,True)
X0=sc(Pi(mul(mul(dA(J1,(1,0)),S),dA(S,(0,2))),5),F(1,2))
assert not delta(X0) and cartan(X0)==Xaxis
v=add(W,sc(X0,-ratio));Vlast=invbasis(1,4,8);pp,nn=rp([delta(x) for x in Vlast]);piv=pp
u=coords(v)
assert delta(add(*(sc(Vlast[j],z)for j,z in u.items())))==v
print('PASS exact Massey W1 =',ratio,'X0 modulo delta, not just Cartan signal',flush=True)
