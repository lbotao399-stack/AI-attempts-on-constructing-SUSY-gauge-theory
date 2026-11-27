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
for dat,extra in ((A,F(394,10**12)),(B,F(225,10**12))):
 for j,row in dat.items():
  dat[j]=[I(x.a-f*extra,x.b+f*extra) for x,f in zip(row,(43,43,14,14,32,32))]

even=[[(x+y)/2 for x,y in zip(A[j],B[j])] for j in range(160)]
def h(x):return I(min(r.a for r in x),max(r.b for r in x))
E=[h(x) for x in zip(*even)]
def out(name,z):print(name,float(z.a),float(z.b))
for lab,a in zip(['c1','c2','tau1','tau2','R1','R2'],E):out(lab+' even integrated mean',a)
p,d=E[2]*E[5]-E[3]*E[4],E[0]*E[3]-E[1]*E[2]
out('union P',p);out('union D',d)
assert p.a>0 and d.a>0
