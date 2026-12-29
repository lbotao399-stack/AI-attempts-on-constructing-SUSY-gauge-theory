#!/usr/bin/env python3
# Requires exact earlier N6 source checker alongside this file.
from pathlib import Path
from hashlib import sha256
src=Path(__file__).with_name('check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py').read_bytes()
assert sha256(src).hexdigest() == 'd799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d'
exec(src.decode().split('expected={(0,2):')[0])
expected={(0,2):(1,1),(0,3):(2,1),(0,4):(10,9),(0,5):(22,13),(0,6):(15,2),(0,7):(2,0),
 (1,1):(1,1),(1,2):(8,7),(1,3):(29,20),(1,4):(36,16),(1,5):(22,5),(1,6):(5,0),
 (2,1):(5,5),(2,2):(28,19),(2,3):(26,7),(2,4):(9,2),(2,5):(3,1),(2,6):(1,0),
 (3,1):(8,6),(3,2):(10,4),(3,3):(4,0),(4,1):(1,1),(4,2):(2,0)}
res={};H={}
for h in range(6):
 for r in range(11-2*h):
  V=invbasis(h,r,10-2*h);R=rank([delta(w) for w in V])
  assert (len(V),R)==expected.get((h,r),(0,0))
  assert all(not delta(delta(w)) for w in V)
  res[h,r]=(V,R)
  HH=len(V)-R-res.get((h,r-1),([],0))[1]
  if HH:H[h,r]=HH
 print('PASS N10 exact h',h,'rank and delta squared',flush=True)
assert H=={(1,3):2,(1,5):1,(2,2):4,(3,1):2,(4,2):1}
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
def weight(A):return A[0]-A[1]
def dd(n):
 for i in range(n+1):yield (i,n-i)
J1=dot(x,zero,True);J2=dot(y,zero,True)
G={'B':(B,sc(C,2),0,0),'J1':(J1,d(S,0),1,1),'J2':(J2,d(S,1),1,-1),'S':(S,{},0,0)}
def get(typ,A):
 p,q,par,w=G[typ];return dA(p,A),dA(q,A),par,w+weight(A)
C31=[('B',(0,1),'J1',(1,1)),('B',(0,2),'J1',(1,0))]
C22=[('J1',(0,1),'J1',(1,2)),('J1',(0,2),'J1',(1,1))]
def check(h,r,tags):
 base=[delta(w) for w in res.get((h-1,r),([],0))[0]]
 old=rank(base)
 for t,A,u,Bi in tags:
  p,q,par,w=get(t,A);p2,q2,_,w2=get(u,Bi)
  assert w+w2==0
  P=Pi(mul(p,p2),5);Q=Pi(add(mul(q,p2),sc(mul(p,q2),(-1)**par)),5)
  assert P and Q and not delta(P) and not delta(Q) and not raise_(P) and not raise_(Q)
  base.append(Q)
 assert rank(base)==old+len(tags)
check(3,1,C31);check(2,2,C22)
Ptop=mul(S,mul(B,B))
assert not delta(Ptop) and not raise_(Ptop)
assert rank([delta(w) for w in res[(4,1)][0]]+[Ptop])==2
assert H[(1,5)]==1
dims={r:sum(len(V) for (h,rr),(V,R) in res.items() if rr==r) for r in range(11)}
ranks={r:sum(R for (h,rr),(V,R) in res.items() if rr==r) for r in range(11)}
Rplus={r:ranks[r]+2*int(r in (1,2)) for r in range(11)}
HH={r:dims[r]-Rplus.get(r-1,0)-Rplus[r] for r in range(11)}
assert HH=={r:int(r in (2,5)) for r in range(11)}
# Each rank upper bound by its saturated adjacent cochain dimensions.
assert all(Rplus[r]==min(dims[r]-Rplus.get(r-1,0),dims.get(r+1,0)-Rplus.get(r+1,0)) for r in range(11))
print('PASS N10 product rank increments 2+2; top B^2 S independent; exact physical rank upper/lower adjacent',dims,Rplus,HH)
