#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
p=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
s=p.read_bytes()
assert sha256(s).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
print("source SHA",sha256(s).hexdigest())
exec(s.decode().split('from functools import lru_cache')[0])
def deriv(P,i):
 arr=[]
 for(e,o),v in P.items():
  for k,t in enumerate(e):
   a=list(t);a[i]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,v))
  for k,t in enumerate(o):
   a=list(t);a[i]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],v))
 return add(*arr)
def H(P,i):
 arr=[]
 for(e,o),v in P.items():
  for k,t in enumerate(e):
   a=list(t);a[i]+=1;arr.append(mono(e[:k]+e[k+1:],(tuple(a),)+o,v))
 return add(*arr)
def Xprime(P):return add(H(deriv(P,1),0),sc(H(deriv(P,0),1),-1))
A=mul(B,B);D=q1(A);X=Xprime(A)
assert q1(B)==sc(C,-2) and Xprime(B)==sc(C,2)
print("quartic raw rank",rank([D,X]),len(D),len(X))
assert not delta(D) and not delta(X)
cart=lambda P:{(e,o):v for (e,o),v in P.items() if all(t[2]==0 for t in e+o)}
print("q1 cart",cart(D),"Xprime cart",cart(X))
pair=mul(B,C)
print("q1 proportional to BC?",D==sc(pair,-4))
W=add(D,X)
print("delta closed D+X",not delta(W),"raw nonzero",bool(W))
print("D+X cart",cart(W))
# source h3 r0 scalar N8: exact δ image basis from pinned invariant enumerator
V=invbasis(3,0,2)
print("primitive count",len(V),"delta rank",rank([delta(v) for v in V]))
print("rank with D",rank([delta(v) for v in V]+[D]),"rank with X",rank([delta(v) for v in V]+[X]),"rank with both",rank([delta(v) for v in V]+[D,X]))
print("3D+X solve",solve([delta(v) for v in V],add(sc(D,3),X))); print("D+4BC solve",solve([delta(v) for v in V],add(D,sc(pair,4))))
assert len(V)==1 and delta(V[0]) and add(D,sc(pair,4))==sc(delta(V[0]),-4) and add(sc(D,3),X)==sc(delta(V[0]),-20)
# display two raw reads
keys=sorted(set(D)|set(X))
for i in keys:
 for j in keys:
  det=D.get(i,0)*X.get(j,0)-D.get(j,0)*X.get(i,0)
  if det:
   print("raw independent 2x2 minor",i,j,D.get(i,0),D.get(j,0),X.get(i,0),X.get(j,0),det)
   raise SystemExit
