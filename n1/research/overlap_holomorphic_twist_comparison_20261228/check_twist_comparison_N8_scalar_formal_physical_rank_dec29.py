#!/usr/bin/env python3
# Requires exact earlier N6 source checker alongside this file.
from pathlib import Path
from hashlib import sha256
src=Path(__file__).with_name('check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py').read_bytes()
assert sha256(src).hexdigest() == 'd799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d'
exec(src.decode().split('expected={(0,2):')[0])
N=8
expected={(0,3):(3,3),(0,4):(8,4),(0,5):(4,0),
          (1,1):(1,1),(1,2):(3,2),(1,3):(11,7),(1,4):(9,2),(1,5):(2,0),
          (2,0):(1,1),(2,1):(2,1),(2,2):(4,2),(2,3):(4,2),(2,4):(2,0),
          (3,0):(1,1),(3,1):(2,0),(4,0):(1,0)}
res={};H={}
for h in range(5):
 for rr in range(9-2*h):
  V=invbasis(h,rr,8-2*h);R=rank([delta(w) for w in V])
  assert all(not delta(delta(w)) for w in V)
  assert (len(V),R)==expected.get((h,rr),(0,0))
  res[h,rr]=(V,R)
  HH=len(V)-R-res.get((h,rr-1),([],0))[1]
  if HH:H[h,rr]=HH
assert H=={(0,4):1,(1,3):2,(2,2):1,(3,1):1,(4,0):1}
def d(P,ix):
 arr=[]
 for(e,o),c in P.items():
  for k,t in enumerate(e):
   a=list(t);a[ix]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,c))
  for k,t in enumerate(o):
   a=list(t);a[ix]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],c))
 return add(*arr)
J1=dot(x,zero,True);J2=dot(y,zero,True)
J=[J1,J2];PS=[d(S,0),d(S,1)]
def op(i,j,k,m):
 return mul(J[i],d(d(J[j],k),m))
def var(i,j,k,m):
 return add(mul(PS[i],d(d(J[j],k),m)),sc(mul(J[i],d(d(PS[j],k),m)),-1))
terms=[(1,0,0,1,1),(-1,0,1,0,1),(-1,1,0,0,1),(1,1,1,0,0)]
Jsrc=add(*(sc(op(i,j,k,m),c) for c,i,j,k,m in terms))
jq=add(*(sc(var(i,j,k,m),c) for c,i,j,k,m in terms))
V11=mul(S,d(d(S,0),0));V12=mul(S,d(d(S,0),1));V22=mul(S,d(d(S,1),1))
Y=add(d(d(V22,0),0),sc(d(d(V12,0),1),-2),d(d(V11,1),1))
BC=mul(B,C)
for P,(h,r),want in [(mul(B,B),(4,0),1),(BC,(3,1),2),(Jsrc,(2,2),2),(jq,(1,3),3),(Y,(0,4),4)]:
 assert not delta(P) and not raise_(P)
 # Exact same free invariant slot; ordinary delta boundary rank.
 old=res.get((h,r-1),([],0))[0]
 if (h,r)!=(4,0): assert rank([delta(w) for w in old]+[P])==want
 else: assert rank([P])==want
print('PASS all N8 scalar δ², exact dimensions/ranks, 6 Hδ dimensions')
print('PASS product B² -> BC; Jsrc -> jq; scalar derivative Y, each independent mod delta boundary')
dims={r:sum(len(V) for (h,rr),(V,R) in res.items() if rr==r) for r in range(9)}
ranks={r:sum(R for (h,rr),(V,R) in res.items() if rr==r) for r in range(9)}
Rplus={r:ranks[r]+int(r in (0,2,3)) for r in range(9)}
assert all(dims[r]==Rplus.get(r-1,0)+Rplus[r] for r in range(9))
print('PASS total scalar complex rank saturation',dims,'rank lower bounds',Rplus)
