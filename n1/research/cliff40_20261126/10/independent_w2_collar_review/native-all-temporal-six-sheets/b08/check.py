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
for dat,extra in ((A,F(371,10**12)),(B,F(414,10**12))):
 for j,row in dat.items():
  dat[j]=[I(x.a-f*extra,x.b+f*extra) for x,f in zip(row,(43,43,14,14,32,32))]


def h(x):return I(min(v.a for v in x),max(v.b for v in x))
def mix(t):
 X=[[x*(1-t)+y*t for x,y in zip(A[j],B[j])] for j in range(160)]
 c1,c2,t1,t2,r1,r2=[h(xs) for xs in zip(*X)]
 p=t1*r2-t2*r1
 d=c1*t2-c2*t1
 print(str(t),*[float(y) for y in (p.a,p.b,d.a,d.b)])
 return p,d
for t in (F(0),F(1,10),F(3,20),F(1,5),F(1,4),F(3,10),F(2,5),F(9,20),F(23,50),F(47,100),F(48,100),F(49,100),F(1,2),F(53,100), F(1)):
 mix(t)
r=[h([B[j][i]-A[j][i] for j in range(160)]) for i in range(6)]
d2=r[0]*r[3]-r[1]*r[2]
assert d2.b<0
p0,d0=mix(F(1,10));p1,d1=mix(F(47,100));p2,_=mix(F(53,100))
assert p0.b<0<p1.a and p2.b<0 and min(d0.a,d1.a)>F(3,10**9)
print('quadratic D coefficient and concavity check:',float(d2.a),float(d2.b))
pe,de=mix(F(1,2))
assert pe.a>F(2,10**14) and de.a>F(2,10**10)
