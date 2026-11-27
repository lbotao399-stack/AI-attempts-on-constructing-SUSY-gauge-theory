from fractions import Fraction as F
from iv import I
from pathlib import Path
import json
def read(p):
 q={}
 for line in Path(p).read_text().splitlines():
  i,seq=line.split(' ',1);q[int(i)]=[I(F(a),F(b)) for a,b in json.loads(seq)]
 assert set(q)==set(range(160))
 return q
A,B=read('newf.out'),read('newr.out')
def hull(xs):return I(min(x.a for x in xs),max(x.b for x in xs))
E,R=[[hull(row) for row in zip(*[[(x+y)/2 if z==0 else y-x for x,y in zip(A[i],B[i])] for i in range(160)])] for z in range(2)]
def wedge(v,w,fi,si):
 return v[fi[0]]*w[si[1]]-v[fi[1]]*w[si[0]]
T=(2,3);S=(4,5);C=(0,1)
p0=wedge(E,E,T,S);p1=wedge(R,E,T,S)+wedge(E,R,T,S);p2=wedge(R,R,T,S)
d0=wedge(E,E,C,T);d1=wedge(R,E,C,T)+wedge(E,R,C,T);d2=wedge(R,R,C,T)
def say(n,p):print(n,float(p.a),float(p.b))
def val(x,a):return a[0]+a[1]*x+a[2]*x*x
for n,c in (('P',(p0,p1,p2)),('D',(d0,d1,d2))):
 for i,f in enumerate(c):say(n+str(i),f)
 for f in (F(-1,100),F(-1,1000),F(0),F(1,1000),F(1,100)):
  say(n+str(f),val(f,c))
assert p0.a>0 and p1.b<0 and p2.b<0
assert val(F(1,1250),(p0,p1,p2)).a>0 and val(F(1,50),(p0,p1,p2)).b<0
for x in (F(-2,5),F(-1,10),F(-3,10),F(-9,100)):
 say('P'+str(x),val(x,(p0,p1,p2)))
print('mass-uniform derivative log odds at equal weight',float(p1.a/4),float(p1.b/4))
assert val(F(-3,10),(p0,p1,p2)).b<0 and val(F(-1,100),(p0,p1,p2)).a>0
Dleft=val(F(-3,10),(d0,d1,d2))
assert d2.b<0 and min(Dleft.a,d0.a)>F(2,10**10)
say('left branch D endpoint',Dleft)
print('strict crossings in reflection mass fraction a∈(.2,.49) and (.5008,.52); left is D-safe throughout; physical equal pairing at a=.5')
