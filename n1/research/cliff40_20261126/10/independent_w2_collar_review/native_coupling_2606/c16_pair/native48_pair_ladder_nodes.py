from fractions import Fraction as Q
from math import factorial,cos,pi
from collections import defaultdict
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R as PROBE
from itertools import combinations
import json
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 22
mask=int(sys.argv[2]);nsite=int(sys.argv[3]);start=int(sys.argv[4])
assert nsite==16 and start==8
key=f'{nsite}_{start}_{mask}'
a=(4,6,5,3);R=[((a[0]+i)%16,(a[1]-i)%16,*a[2:]) for i in range(start,start+nsite)]
Y={y for x in R for y in neighbors(x)}
sg=lambda o,v:(lambda e:qsign(e[:4],e[4],0,1))(edge(o,v)[0])

marks=sorted(e for e in PROBE[0] if any(e[:4]==o or ((e[0]+(e[4]==0))%16,(e[1]+(e[4]==1))%16,(e[2]+(e[4]==2))%16,(e[3]+(e[4]==3))%16)==o for o in Y))
assert len(marks)==6

src=[(R[(v-start)%16][0],R[(v-start)%16][1],R[(v-start)%16][2]+2,R[(v-start)%16][3]) for v in (0,1)]
Y0=Y.copy()
Y|={y for x in src for y in neighbors(x)}
assert len(Y)==108
one=defaultdict(list); pair=defaultdict(list); su=defaultdict(list);sp=[];rg={}
for y in sorted(Y):
 Z=set(neighbors(y)); ids=sorted(i for i,a in enumerate(R) if a in Z)
 bs=sorted(i for i,a in enumerate(src) if a in Z)
 if ids==[0,nsite-1]:ids=ids[::-1]
 own=[R[i] for i in ids]+[src[i] for i in bs]
 assert len(own) in (1,2)
 L=[]
 for z in sorted(Z):
  e=edge(y,z)[0]
  k=(int(PROBE[0][e]) if (e in marks and mask>>marks.index(e)&1) else 0)*(1 if e[:4]==y else -1)
  assert e not in PROBE[0] or e in marks
  g=0 if z not in own else 1+own.index(z)
  L.append((g,sg(y,z),k))
 h=sum(s for g,s,k in L if g==0); a=sum(s for g,s,k in L if g==1);b=sum(s for g,s,k in L if g==2)
 D=defaultdict(int);V=defaultdict(int)
 for (u,s,k),(v,t,l) in combinations(sorted(L),2):
  D[u,v]+=s*t*(l-k);V[u,v]+=s*t*(l-k)**2
 row=(h,a,b,D[0,1],D[0,2],D[1,2],V[0,0],V[0,1],V[0,2],V[1,2])
 if not ids:
  assert not any(row[3:])
  if len(bs)==1:su[bs[0]].append((h,a))
  else:sp.append((h,a,b))
 elif bs:
  assert len(ids)==len(bs)==1 and not any(row[3:]) and a==b==1
  rg[bs[0]]=(h,a,b)
 elif len(ids)==1:one[ids[0]].append(row)
 else:
  assert len(ids)==2 and (ids[1]-ids[0])%nsite==1
  pair[ids[0]].append(row)
assert sum(map(len,one.values()))==62 and len(pair)==16 and all(len(w)==2 for w in pair.values())
assert len(sp)==2 and [len(su[i]) for i in (0,1)]==[5,5] and len(rg)==2
def atan(x):
 a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
 return a,a+x**65/65
a1,a2=atan(Q(1,5)),atan(Q(1,239))
pilo=16*a1[0]-4*a2[1];pihi=16*a1[1]-4*a2[0]
def lohi_cos(x):
 s=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(22))
 return s,s+x**44/factorial(44)
def sq(t):return (0 if t[0]<=0<=t[1] else min(x*x for x in t),max(x*x for x in t))
def cheb(n):
 return [((lohi_cos(pihi*i/(n+1))[0],lohi_cos(pilo*i/(n+1))[1])) for i in range(1,n+1)]
def poly(t,x):return sum(y*x**k for k,y in enumerate(t))
def Leg(n):
 A=[Q(1)];B=[Q(),Q(1)]
 for j in range(1,n):
  T=[Q()]*(j+2)
  for k,x in enumerate(B):T[k+1]+=Q(2*j+1,j+1)*x
  for k,x in enumerate(A):T[k]-=Q(j,j+1)*x
  A,B=B,T
 return B
def leg_nodes(n):
 t=Leg(n);pj=[j*t[j] for j in range(1,len(t))]
 maxdd=sum(j*(j-1)*abs(t[j]) for j in range(2,len(t)))
 prev=Q(1);ans=[]
 for i in range(1,n+1):
  x=cos(pi*(i-.25)/(n+.5))
  for j in range(15):
   a,b=1.,x
   for l in range(1,n):a,b=b,((2*l+1)*x*b-l*a)/(l+1)
   g=b;p=n*(x*b-a)/(x*x-1);x-=g/p
  g=Q(str(x));D=Q(1,10**11)
  lo,hi=g-D,g+D
  assert -1<lo<hi<prev and poly(t,lo)*poly(t,hi)<0
  # Exact sign bisection to 1e-33. Exact zero root handled.
  while hi-lo>Q(1,10**33):
   mid=(lo+hi)/2;u=poly(t,mid)
   if not u:lo=hi=mid;break
   if u*poly(t,lo)>0:lo=mid
   else:hi=mid
  prev=lo
  x0=(lo+hi)/2;D=(hi-lo)/2
  p0=poly(pj,x0);p2=sq((p0-D*maxdd,p0+D*maxdd));z=sq((lo,hi))
  assert p2[0]>0
  w=(1/((1-z[0])*p2[1]),1/((1-z[1])*p2[0]))
  ans.append(((lo,hi),w))
 return ans
def dec(x,up):
 D=10**30
 z=-(-x*D//1) if up else x*D//1
 return str(z)+ 'e-30'
def emit(t):return ' '.join(dec(x,i) for i,x in enumerate(t))
n=4*N+1
with open(f'native48_pair_ladder_{key}.txt','w') as f:
 print(n,N+3,nsite,file=f)
 for v in cheb(n):
  sqv=sq(v);w=tuple(Q(2,n+1)*(1-z) for z in sqv[::-1])
  print(emit(v),emit(w),file=f)
 for v,w in leg_nodes(N+3):print(emit(v),emit(w),file=f)
 for i in (0,1):
  print(len(su[i]),*(v for aa in su[i] for v in aa),file=f)
 for i in (0,1):print(*rg[i],file=f)
 print(*(v for z in sp for v in z),file=f)
 for i in range(len(R)):
  print(len(one[i]),*(v for aa in one[i] for v in aa),file=f)
 for j in range(len(R)):
  print(*(v for aa in pair[j] for v in aa),file=f)
# Unmarked arc i=2 through i=15 in the original coordinate, 13 edges.
arc=[(i-start)%16 for i in range(2,15)]
interior=[(i-start)%16 for i in range(3,15)]
assert all(row==(6,1,1,0,0,0,0,0,0,0) for p in arc for row in pair[p])
assert all(row==(7,1,0,0,0,0,0,0,0,0) for p in interior for row in one[p])
assert nsite-1 in arc
print(json.dumps(dict(arc=arc,interior_unaries=interior,sites=R,one_body=one,two_body=pair,quadrature=[n,N+1],native_odd_factors=len(Y),target_pair_index=(-start)%16,mark_roster=marks,active_mask=mask,source_sites=src,source_unary=su,source_shared=sp,rungs=rg,key=key),indent=2))
