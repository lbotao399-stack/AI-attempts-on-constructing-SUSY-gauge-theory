#!/usr/bin/env python3
"""Exact physical associated-rank lower bounds via operation-defined B,J,S products in every highest-spin sector N<=8."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
src=Path(__file__).with_name('check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py').read_bytes()
assert sha256(src).hexdigest()=='d799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d'
exec(src.decode().split('expected={(0,2):')[0])
def invhighest(h,r,j,w):
 if j<r or abs(w)>j or (w-j)%2:return []
 al=[(i,d-i,c) for d in range(j+1) for i in range(d+1) for c in colors]
 evs=[(sum(t[0]+t[1] for t in e),sum(t[0]-t[1] for t in e),e) for e in degreechoose(al,h,j-r,True) if sum(t[0]+t[1] for t in e)<=j-r]
 od=defaultdict(list)
 for o in degreechoose([t for t in al if t[:2]!=zero],r,j,False):
  d=sum(t[0]+t[1] for t in o)
  if d<=j:od[d,sum(t[0]-t[1] for t in o)].append(o)
 piv={};out=[]
 for d,m,e in evs:
  for o in od[j-d,w-m]:
   v=mono(e,o);col={}
   for a,u in enumerate([raise_(v),colrot(v,0),colrot(v,1)]):
    col.update({(a,k):c for k,c in u.items()})
   while col:
    k=min(col);c=col[k]
    if k not in piv:
     piv[k]=sc(col,1/c),sc(v,1/c);break
    u,z=piv[k];col=add(col,sc(u,-c));v=add(v,sc(z,-c))
   else:out.append(v)
 return out
def deriv(P,i):
 arr=[]
 for(e,o),c in P.items():
  for k,t in enumerate(e):
   a=list(t);a[i]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,c))
  for k,t in enumerate(o):
   a=list(t);a[i]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],c))
 return add(*arr)
def lowering(w):
 arr=[]
 for(e,o),c in w.items():
  for k,t in enumerate(e):
   if t[0]:arr.append(mono(e[:k]+((t[0]-1,t[1]+1,t[2]),)+e[k+1:],o,c*t[0]))
  for k,t in enumerate(o):
   if t[0]:arr.append(mono(e,o[:k]+((t[0]-1,t[1]+1,t[2]),)+o[k+1:],c*t[0]))
 return add(*arr)
def Pi(v,w,N):
 for k in range(1,(N-w)//2+1):v=add(v,sc(lowering(raise_(v)),F(-1,k*(w+k+1))))
 return v
J1=dot(x,zero,True);J2=dot(y,zero,True)
G0=[(4,2,0,0,B,sc(C,2),'B'),(3,1,1,1,J1,deriv(S,0),'J1'),(3,1,1,-1,J2,deriv(S,1),'J2'),(2,0,2,0,S,{},'S')]
def gens(N):
 out=[]
 for n,h,r,w,a,b,name in G0:
  for d in range(N-n+1):
   for i in range(d+1):
    j=d-i;p=a;q=b
    for _ in range(i):p=deriv(p,0);q=deriv(q,0)
    for _ in range(j):p=deriv(p,1);q=deriv(q,1)
    if p:out.append((n+d,h,r,w+i-j,p,q,(name,i,j)))
 return sorted(out,key=lambda u:(u[0],u[6]))
def lists(N):
 gg=gens(N);out=defaultdict(list)
 def rec(start,n,h,r,w,P,Q,tags):
  if n==N:
   if w>=0 and P:
    p=Pi(P,w,N);q=Pi(Q,w,N)
    if p and q:
     assert not delta(p) and not delta(q) and not raise_(p) and not raise_(q)
     out[(h,r,w)].append((p,q,tags))
   return
  for a in range(start,len(gg)):
   nn,hh,rr,ww,p,q,t=gg[a]
   if n+nn>N:break
   rec(a+int(rr%2==1),n+nn,h+hh,r+rr,w+ww,mul(P,p),add(mul(Q,p),sc(mul(P,q),(-1)**r)),tags+(t,))
 rec(0,0,0,0,0,mono(),{},())
 return out
import sys
Ns=[int(n) for n in sys.argv[1:]] or list(range(2,9))
for N in Ns:
 spaces={};Rs={};H={}
 for h in range(N//2+1):
  j=N-2*h
  for r in range(j+1):
   for w in range(j%2,j+1,2):
    V=invhighest(h,r,j,w);Rk=rank([delta(v) for v in V])
    spaces[h,r,w]=V;Rs[h,r,w]=Rk
    H[h,r,w]=len(V)-Rk-Rs.get((h,r-1,w),0)
    assert H[h,r,w]>=0
 M=lists(N);inc={}
 for (h,r,w),a in M.items():
  base=[delta(v) for v in spaces.get((h-1,r,w),[])]
  rk=rank(base);assert rk==Rs.get((h-1,r,w),0)
  inc[h,r,w]=rank(base+[q for p,q,t in a])-rk
  assert inc[h,r,w]<=min(H.get((h,r,w),0),H.get((h-1,r+1,w),0))
 print('N',N,'Hdelta',[(a,d) for a,d in H.items() if d],flush=True)
 print('N',N,'physical product increments',[(a,d) for a,d in inc.items() if d],flush=True)
 for w in range(N%2,N+1,2):
  dims={r:sum(len(V) for (h,rr,ww),V in spaces.items() if rr==r and ww==w) for r in range(N+1)}
  lower={r:sum(v for (h,rr,ww),v in Rs.items() if rr==r and ww==w)+sum(v for (h,rr,ww),v in inc.items() if rr==r and ww==w) for r in range(N+1)}
  assert all(lower[r]+lower.get(r-1,0)<=dims[r] for r in range(N+1))
  upper={r:dims[r]-lower[r]-lower.get(r-1,0) for r in range(N+1)}
  exact=all(lower[r]==min(dims[r]-lower.get(r-1,0),dims.get(r+1,0)-lower.get(r+1,0)) for r in range(N+1))
  if sum(dims.values()):
   print('N',N,'highest weight',w,'rank saturation',exact,'H upper',[(r,v) for r,v in upper.items() if v],flush=True)
print('PASS full highest physical lower-rank tests')
