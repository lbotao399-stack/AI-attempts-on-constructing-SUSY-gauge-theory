"""Exact finite formal receiver/calibration for the curved physical U criterion.
The actual moved-reader/t limit is NOT computed here."""
from pathlib import Path
from hashlib import sha256
import runpy
p=Path(__file__).with_name('check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb'
ns=runpy.run_path(str(p));globals().update(ns)
def Ag(P,i):
 terms=[]
 for (e,o),c in P.items():
  for j,a in enumerate(o):
   if a[i]:
    b=list(a);b[i]-=1
    terms.append(mono(e+(tuple(b),),o[:j]+o[j+1:],c*a[i]*(-1)**j))
 return add(*terms)
V11=mul(S,dA(S,(2,0)));V12=mul(S,dA(S,(1,1)));V22=mul(S,dA(S,(0,2)))
W0=add(Ag(add(dA(V11,(0,1)),sc(dA(V12,(1,0)),-1)),0),Ag(add(dA(V12,(0,1)),sc(dA(V22,(1,0)),-1)),1))
Y8=add(dA(V11,(0,2)),sc(dA(V12,(1,1)),-2),dA(V22,(2,0)))
assert not delta(W0)
assert cartan(qfast(W0))==sc(cartan(Y8),-1)
Lref=dpre(invbasis(1,3,6),V0)
axV=cartan(add(V1,sc(qfast(Lref),-1)))
yax=cartan(Y8); keyy=next(iter(yax))
k=axV.get(keyy,0)/yax[keyy]
assert k==F(1,16) and axV==sc(yax,k)
ax=cartan(Xaxis); key=next(iter(ax))
def axis_ratio(v):
 z=cartan(v).get(key,0)/ax[key]
 assert cartan(v)==sc(ax,z)
 return z
assert axis_ratio(mul(S,Lref))==F(1,4)
assert axis_ratio(mul(S,W0))==6
J=[dot(x,zero,True),dot(y,zero,True)]
ps=[dA(S,(1,0)),dA(S,(0,1))]
terms0=[(1,0,0,(0,2)),(-1,0,1,(1,1)),(-1,1,0,(1,1)),(1,1,1,(2,0))]
Lj=add(*(sc(add(mul(ps[i],dA(J[j],der)),sc(mul(J[i],dA(ps[j],der)),-1)),c) for c,i,j,der in terms0))
assert not delta(Lj)
assert axis_ratio(mul(S,Lj))==0
assert axis_ratio(sc(mul(S,Vprim0),2))==2*(F(1,4)-F(1,16)*6)==F(-1,4)
# Formal strictly commutative gauge at first order.
def hhalf(A,D):return sc(hnorm(A,D),F(1,2))
m1SC=m1pure(S,C); hSC=hnorm(S,C)
assert m1SC==sc(delta(hSC),F(1,2))
assert K1==sc(hSC,F(1,2))
m1pSC=add(m1SC,sc(delta(hhalf(S,C)),-1))
K1p=add(K1,sc(hhalf(S,C),-1))
assert not m1pSC and not K1p
m1pSK0=add(m1pure(S,K0),sc(delta(hhalf(S,K0)),-1),sc(hhalf(S,mul(S,C)),-1))
m1pZC=add(m1pure(Z,C),sc(delta(hhalf(Z,C)),-1),sc(hhalf(mul(S,S),C),-1))
H1pC=add(hassoc(C),sc(mul(S,hhalf(S,C)),-1),sc(hhalf(S,mul(S,C)),-1),hhalf(mul(S,S),C))
V1p=add(mul(S,K1p),m1pSK0,sc(m1pZC,-1),sc(H1pC,-1))
assert not cartan(m1pSK0) and not cartan(m1pZC)
assert cartan(V1p)==cartan(V1)
assert add(V1p,sc(V1,-1))==delta(add(sc(hhalf(S,K0),-1),hhalf(Z,C)))
print('PASS formal receiver: S Lref=1/4, S W0=6, S L_j=0, residual Y8/16, correction W0 coefficient -1/16, 2 S L=-1/4')
print('PASS formal commutative gauge: m1(S,C)=δhSC/2, K1=hSC/2; symmetric m1SC=K1=0, symmetric direct V1 axis zero, V1 axis invariant')
print('Actual moved-reader residue/t and normalized curved U remain unproved.')
