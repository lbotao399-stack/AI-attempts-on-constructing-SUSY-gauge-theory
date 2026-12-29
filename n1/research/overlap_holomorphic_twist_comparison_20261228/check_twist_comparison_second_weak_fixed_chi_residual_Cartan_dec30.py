"""Exact formal fixed residual Cartan split; no physical coefficient.
Run with primary benchmark path as argument (or beside this checker)."""
import runpy,sys
from pathlib import Path
from hashlib import sha256
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
globals().update(runpy.run_path(str(p)))
def Ag(P,i):
 terms=[]
 for (e,o),c in P.items():
  for j,a in enumerate(o):
   if a[i]:
    b0=list(a);b0[i]-=1
    terms.append(mono(e+(tuple(b0),),o[:j]+o[j+1:],c*a[i]*(-1)**j))
 return add(*terms)
V11=mul(S,dA(S,(2,0)));V12=mul(S,dA(S,(1,1)));V22=mul(S,dA(S,(0,2)))
W0=add(Ag(add(dA(V11,(0,1)),sc(dA(V12,(1,0)),-1)),0),Ag(add(dA(V12,(0,1)),sc(dA(V22,(1,0)),-1)),1))
Y8=add(dA(V11,(0,2)),sc(dA(V12,(1,1)),-2),dA(V22,(2,0)))
ext=mono(o=((0,1,0),(0,3,0),(1,0,0),(3,0,0)))
mix=mono(o=((0,1,0),(1,0,0),(1,2,0),(2,1,0)))
def read(a,k):
 d=cartan(a);kk=next(iter(k));return d.get(kk,0)/k[kk]
terms={'SY2':mul(S,Y2),'m1SY1':m1pure(S,Y1),'m2':m2,'minusQ2U0':sc(Q2bar(U0),-1),'minusQ1U1new':sc(qfast(U1new),-1),'minusQ1W0/24':sc(qfast(W0),-F(1,24))}
expected=[(F(1,108),F(1,36)),(0,0),(F(5,54),F(5,18)),(0,0),(F(-11,108),F(-11,36)),(F(1,12),F(1,4))]
for (k,a),v in zip(terms.items(),expected):
 got=(read(a,ext),read(a,mix));assert got==v;print(k,*got)
r=add(*terms.values())
print('SUM',read(r,ext),read(r,mix),'Y8',read(Y8,ext),read(Y8,mix))
assert cartan(r)==sc(cartan(Y8),F(1,24))
mZB=m1pure(Z,B)
vU1=add(U1new,sc(mZB,-1),sc(W0,F(1,24)))
for k,a in [('Q1_m1ZB',qfast(mZB)),('Q1_U1chi0',qfast(vU1)),('Q1_tree_terms_sum',add(qfast(mZB),qfast(vU1)))]:
 print(k,read(a,ext),read(a,mix))
print('PASS exact fixed residual Cartan split; no physical coefficient')
