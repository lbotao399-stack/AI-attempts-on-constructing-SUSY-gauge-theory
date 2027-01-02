"""Exact integer local filling certificate for hard2 tree quotient."""
from itertools import product,combinations
from collections import Counter
from math import prod
def step(x,i,N):return tuple((v+(k==i))%N for k,v in enumerate(x))
def root_bits(x,N):
 b=tuple(0 if v%2 else 1 for v in x)
 return tuple((v-k)%N for v,k in zip(x,b)),b
def path_edges(r,dirs,N):
 E=[]
 for i in dirs:E.append((r,i));r=step(r,i,N)
 return E,r
def add(c,d,k=1):
 for x,v in d.items():c[x]+=k*v
 for x in list(c):
  if c[x]==0:del c[x]
def face_row(x,i,j,N):
 assert i<j
 return Counter({(x,i):1,(step(x,i,N),j):1,(step(x,j,N),i):-1,(x,j):-1})
def active_set(N):
 sites=list(product(range(N),repeat=4));tree=set();forced=set()
 for x in sites:
  r,b=root_bits(x,N)
  inds=[j for j,k in enumerate(b) if k]
  if inds:
   i=inds[-1];p=list(x);p[i]=(p[i]-1)%N;tree.add((tuple(p),i))
  else:
   for i in range(4):forced.add((step(x,i,N),i))
 active={(x,i) for x in sites for i in range(4)}-tree-forced
 return sites,tree,forced,active
n=0;mx=0;incmx=0
for N in [4,6,8]:
 sites,tree,forced,active=active_set(N)
 V=(N//2)**4
 assert len(tree)==15*V and len(forced)==4*V and len(active)==45*V and not tree&forced
 incidence=Counter()
 for x,i in active:
  r,b=root_bits(x,N);y=step(x,i,N);s,c=root_bits(y,N)
  A=[j for j,k in enumerate(b) if k]+[i]
  B=(([i,i] if b[i] else [])+[j for j,k in enumerate(c) if k])
  E,v=path_edges(r,A,N);F,w=path_edges(r,B,N);assert y==v==w
  P=Counter(E)
  add(P,Counter(F),-1)
  PA=Counter({e:v for e,v in P.items() if e in active})
  assert PA==Counter({(x,i):1})
  faces=Counter();R=Counter();pcount=0;cur=A[:]
  for k,d in enumerate(B):
   j=cur.index(d,k)
   while j>k:
    a,b2=cur[j-1:j+1];assert a!=b2
    _,start=path_edges(r,cur[:j-1],N)
    si,sj=sorted((a,b2));sgn=1 if a==si else -1
    add(R,face_row(start,si,sj,N),sgn)
    faces[start,si,sj]+=1
    cur[j-1:j+1]=[b2,a];j-=1;pcount+=1
  assert cur==B and R==P and pcount<=10
  incidence.update(faces);n+=1;mx=max(mx,pcount)
 for z in sites:
  if all(x%2 for x in z):
   for i,j in combinations(range(4),2):
    actual={e:v for e,v in face_row(z,i,j,N).items() if e in active}
    assert actual=={(step(z,j,N),i):-1}
 incmx=max(incmx,max(incidence.values()))
 print("fine side",N,"V",V,"active",len(active),"max face incidence",max(incidence.values()))
print("PASS",n,"exact active-link local curl fillings; max swaps",mx,"tested max incidence",incmx,"all odd-root face rows exactly one active edge")
