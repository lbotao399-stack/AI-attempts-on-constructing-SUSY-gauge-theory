#!/usr/bin/env python3
# Exact dependency: check_twist_comparison_BS_lower_MN_operation_defined_shell_source_dec29.py
# SHA256 36a1279262b031c7cd299b0a8f8541bc3061f585276b651a0684568319d6259b
from pathlib import Path
import runpy
exec(Path(__file__).with_name('check_twist_comparison_BS_lower_MN_operation_defined_shell_source_dec29.py').read_text())

def oddtri(U,V,W):
 return add(*(mono(o=(U+(a,),V+(b,),W+(c,)),c=eps(a,b,c)) for a,b,c in product(colors,repeat=3)))
def Aq(P,i):
 arr=[]
 for (e,o),c in P.items():
  for k,t in enumerate(o):
   if t[i]>=2:
    a=list(t);a[i]-=2
    arr.append(mono(e=e+(tuple(a),),o=o[:k]+o[k+1:],c=c*(-1)**k*t[i]*(t[i]-1)))
 return add(*arr)
def scalar2(P):
 a=lowering(raising(P));aa=lowering(raising(a))
 return add(P,sc(a,F(-2,3)),sc(aa,F(1,12)))

# L_i+1000 L_ij eigenvalue on pure odd triple, from First (11).
def eig(labels,i):
 j=1-i
 return sum(t[i]*(t[i]-1)*(2*t[i]-1)+1000*t[i]**2*t[j] for t in labels)
def Lop(P,i):
 return clean({k:v*eig(k[1],i) for k,v in P.items()})

used={}
def make(T):
 T=tuple(sorted(T))
 if T in used:return used[T]
 if all(sum(t)==1 for t in T):
  out=oddtri(*T)
  used[T]=out
  return out
 # deterministic derivative reversal
 target=max(T,key=lambda t:(sum(t),t))
 i=0 if target[0] else 1
 prev=list(target);prev[i]-=1;prev=tuple(prev)
 Q=list(T);Q.remove(target);Q.append(prev);Q=tuple(sorted(Q))
 D=d(make(Q),i)
 # scalar interpolation on possible spectra of all raised terms.
 vals={eig(k[1],i) for k in D}
 want=eig(T,i)
 assert want in vals
 for lam in sorted(vals-{want}):
  D=sc(add(Lop(D,i),sc(D,-lam)),F(1,want-lam))
 D=sc(D,F(1,Q.count(prev)))
 assert D==oddtri(*T)
 used[T]=D
 return D

seq0=[(1,((0,1),(0,1),(4,0))),(-2,((0,1),(1,0),(3,1))),(1,((1,0),(1,0),(2,2)))]
seq1=[(1,((0,1),(1,1),(3,0))),(-1,((0,1),(2,0),(2,1))),(-1,((0,2),(1,0),(3,0))),(1,((1,0),(1,1),(2,1)))]
V0=add(*(sc(make(t),a) for a,t in seq0))
V1=add(*(sc(make(t),a) for a,t in seq1))
assert not raising(V0) and not raising(V1)
S0=scalar2(Aq(V0,0));S1=scalar2(Aq(V1,0))
assert S0==sc(PA,F(20,3))
assert S1==sc(PB,-4)
Pnew=add(sc(S0,F(-1,80)),sc(S1,F(1,24)))
Ptarget=add(sc(PA,F(-1,12)),sc(PB,F(-1,6)))
assert Pnew==Ptarget and delta(Pnew)==SC
print('PASS deterministic First interpolation construction through N6, number of distinct triple words',len(used))
print('PASS spin1 V0,V1 and scalar quadratic shells (20/3) PA and -4 PB, exact P and delta P=SC')
