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

P0=Pi(add(mul(mul(B,dA(S,(0,2))),dA(S,(2,0))),sc(mul(mul(dA(B,(0,2)),S),dA(S,(2,0))),2)),6)
assert len(P0)==693 and not delta(P0) and not raise_(P0)
print('P0 size',len(P0),flush=True)
# Exact solve using selected prime pivot rows as minor, then full rational identity.
def preimage(A,b):
 rows,ii,rest=rmod(A);n=len(rows)
 M=[[A[j].get(i,F(0)) for j in ii]+[b.get(i,F(0))] for i in rows]
 for j in range(n):
  i=next(i for i in range(j,n) if M[i][j]);M[i],M[j]=M[j],M[i];t=M[j][j];M[j]=[v/t for v in M[j]]
  for i in range(n):
   if i==j or not M[i][j]:continue
   t=M[i][j];M[i]=[a-t*b for a,b in zip(M[i],M[j])]
 coeff={j:M[k][-1] for k,j in enumerate(ii) if M[k][-1]}
 assert b==add(*(sc(A[j],v) for j,v in coeff.items()))
 return coeff
q=qfast(P0);assert not delta(q)
V=invbasis(1,4,10);assert len(V)==133
c1=preimage([delta(v) for v in V],sc(q,-1))
P1=add(*(sc(V[j],v) for j,v in c1.items()))
assert len(P1)==7929 and len(c1)==68 and not add(delta(P1),q) and not raise_(P1)
print('P1 size',len(P1),'nonzero primitive coords',len(c1),flush=True)
print('P1 basis coordinates',sorted(c1.items()),flush=True)
# Q2 fan raw LLC f=epsilon convention n=2, raw units g^3/(32pi²)^2.
# Set f=-epsilon to make primary Q0/g=delta; Q1 f^2 unchanged, Q2 f^3 flips sign.
# Shape q2(P) below is raw f=epsilon; use -q2(P) in delta+t Q1+t^2 Q2 t=g/(32pi²).
# endpoint translations and weights as in LLC eq-sum-N4-points.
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
qq=sc(q2(P0),-1);print('q2 size',len(qq),'q1² size',len(qfast(q)),flush=True)
assert len(qq)==2694 and not add(delta(qq),qfast(q)),('QME second identity failed',len(add(delta(qq),qfast(q))))
R2=add(qq,qfast(P1));assert not delta(R2)
V2=invbasis(0,4,12);assert len(V2)==32
c2=preimage([delta(v) for v in V2],sc(R2,-1))
P2=add(*(sc(V2[j],v) for j,v in c2.items()))
assert len(P2)==2526 and len(c2)==25 and not add(delta(P2),R2) and not raise_(P2)
assert not qfast(P2)
print('P2 size',len(P2),'nonzero primitive coords',len(c2),flush=True)
print('P2 basis coordinates',sorted(c2.items()),flush=True)
print('PASS explicit all-order formal P0+tP1+t²P2 using raw Q2 and exact QME identity',flush=True)
