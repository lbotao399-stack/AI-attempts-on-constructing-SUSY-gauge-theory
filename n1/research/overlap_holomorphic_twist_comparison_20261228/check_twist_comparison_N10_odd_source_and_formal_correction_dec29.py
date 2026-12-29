#!/usr/bin/env python3
# Requires exact earlier N6 source checker alongside this file.
from pathlib import Path
from hashlib import sha256
src=Path(__file__).with_name('check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py').read_bytes()
assert sha256(src).hexdigest() == 'd799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d'
exec(src.decode().split('expected={(0,2):')[0])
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
def term(Bidx,t,pair1,pair2):
 return mul(mul(dot(t,Bidx,True),dot(*pair1)),dot(*pair2))
raw=add(sc(term((0,1),y,(y,x),(y,(3,0))),F(2,3)),sc(term((0,2),x,(y,x),(x,z)),4),term(zero,v,(y,x),(z,u)),sc(term(y,y,(y,x),(z,u)),3))
x0=Pi(raw,4)
assert not raise_(x0) and not delta(x0)
axis={(e,o):q for(e,o),q in x0.items() if all(t[2]==0 for t in e+o)}
assert axis==mono(e=(zero+(0,),),o=(x+(0,),y+(0,),u+(0,),z+(0,),v+(0,)))
print('x0',len(x0),'axis',axis,flush=True)
qq=q1mixed(x0)
assert not delta(qq)
V=invbasis(0,5,10); assert len(V)==22;columns=[delta(w) for w in V]
assert rank(columns)==rank(columns+[qq])==13
print('PASS exact shifted Q1 is a delta-boundary',len(qq),flush=True)
piv={}
for i,col in enumerate(columns):
 uu={i:F(1)}
 while col:
  k=min(col);c=col[k]
  if k not in piv:piv[k]=sc(col,1/c),sc(uu,1/c);break
  a,b=piv[k];col=add(col,sc(a,-c));uu=add(uu,sc(b,-c))
want=qq.copy();uu={}
while want:
 k=min(want);c=want[k];a,b=piv[k];want=add(want,sc(a,-c));uu=add(uu,sc(b,c))
x1=add(*(sc(V[i],c) for i,c in uu.items()))
assert delta(x1)==qq and not q1mixed(x1)
assert len(x1)==981 and len(x0)==231
print('PASS exact all-order odd corrected lift, x0=231 and x1=981 monomials',sorted(uu.items()),flush=True)
Pprod=sc(Pi(mul(d(J1,0),mul(S,d(d(S,1),1))),5),F(1,2))
assert not delta(Pprod) and not raise_(Pprod)
assert {(e,o):q for(e,o),q in Pprod.items() if all(t[2]==0 for t in e+o)}==axis
Vr4=invbasis(1,4,8); assert len(Vr4)==36
old=[delta(w) for w in Vr4]
assert rank(old)==rank(old+[add(x0,sc(Pprod,-1))])==16
print('PASS same odd relative class from actual separated low product source, axis bx y u z v')
