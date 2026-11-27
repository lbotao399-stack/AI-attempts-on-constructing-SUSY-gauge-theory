from fractions import Fraction as F
from iv import I
from pathlib import Path
import json
def read(p):
 q={}
 for line in Path(p).read_text().splitlines():
  i,seq=line.split(' ',1);q[int(i)]=[I(F(a),F(b)) for a,b in json.loads(seq)]
 assert set(q)==set(range(25))
 return q
A,B=read('f.out'),read('r.out')
odd=[];even=[];cov=[];vv=[]
for j in range(25):
 e=[(x+y)/2 for x,y in zip(A[j],B[j])]
 o=[(x-y)/2 for x,y in zip(A[j],B[j])]
 even.append(e);odd.append(o)
 cov.append(o[1]*o[2]);vv.append(o[2]*o[2])
def h(x):return I(min(r.a for r in x),max(r.b for r in x))
E=[h(x) for x in zip(*even)];O=[h(x) for x in zip(*odd)]
def out(name,z):print(name,float(z.a),float(z.b))
for lab,a,b in zip(['c1','c2','tau1','tau2','R1','R2'],E,O):out(lab+' even',a);out(lab+' odd',b)
cv,v=h(cov),h(vv)
out('omitted covariance c2,tau1',cv)
out('omitted variance tau1',v)
out('union P',E[2]*E[5]-E[3]*E[4])
out('union D',E[0]*E[3]-E[1]*E[2])
assert v.a>F(1,10**7)
PV=lambda x:(x.b-x.a)**2/4
pc=(E[1].b-E[1].a)*(E[2].b-E[2].a)/4
vEven=PV(E[2])
assert vEven<F(108,10**14) and pc<F(73,10**13)
print('even-mean tau1 variance cap',float(vEven),'even cross covariance abs cap',float(pc))
print('true union covariance bracket', float(cv.a-pc), float(cv.b+pc))
print('suppressed fraction upper',float(vEven/v.a))
