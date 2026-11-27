from itertools import permutations,product
from fractions import Fraction as F
from collections import Counter
from math import prod
RR=21; N=6; L=3; J=4
ys=list(range(-RR,RR+1)); nn=len(ys)
wv={v:F(n,3**J) for v,n in Counter(map(sum,product((-1,0,1),repeat=J))).items()}
other=(1,2,3)
def f(t): return (t-2)//6
def bd(c,s,avg):
 # one actual link e=(1,s), all other original link phases zero.
 def X(g):
  return sum(w*g(v) for v,w in wv.items()) if avg else g(0)
 b0=F(sum(f(c[0]+y) for y in ys),nn)-X(lambda v:f(c[0]+v))
 out=F(0)
 for p in permutations(range(4)):
  ids=set(p[:p.index(0)])
  b=b0
  for j in other:
   if j in ids:b*=F(sum((c[j]+y-s[j-1])%6==0 for y in ys),nn)
   else:b*=X(lambda v:int((c[j]+v-s[j-1])%6==0))
  out+=b
 return out/24
def dot(s,c=(0,0,0,0)):
 d=(c[0]+3,*c[1:])
 E=sum(w*(f(c[0]+v+3)-f(c[0]+v)) for v,w in wv.items())
 for j in other:E*=sum(w for v,w in wv.items() if (c[j]+v-s[j-1])%6==0)
 return bd(c,s,False)-bd(c,s,True)+E-bd(d,s,False)+bd(d,s,True)
out=sorted((dot(s),s) for s in product(range(N),repeat=3))
print(out[:4],out[-5:]); print(dot((0,0,0)),sum(v for v,s in out))
def S(axis,c):
 d=list(c);d[axis]+=3;d=tuple(d)
 E=F(0)
 if axis==0:
  E=sum(w*(f(c[0]+v+3)-f(c[0]+v)) for v,w in wv.items())
  for j in other:E*=sum(w for v,w in wv.items() if (c[j]+v)%6==0)
 s=(0,0,0)
 return bd(c,s,False)-bd(c,s,True)+E-bd(d,s,False)+bd(d,s,True)
ms={(1,(0,0,0,0)),(1,(3,0,0,0))}
allout={(i,c):S(i,c) for i,c in product(range(4),product((0,3),repeat=4))}
print('marks', [allout[m] for m in sorted(ms)],sum(allout[m] for m in ms)); print('Q',sum(v*v for m,v in allout.items() if m not in ms), float(sum(v*v for m,v in allout.items() if m not in ms))); print('maxabs',max(map(abs,allout.values())))

cut=F(1,512*43**8)
t1=cut/8; t2=cut/9
assert t1>F(2,10**17) and t2>F(18,10**18)
assert 7*t1<cut
assert (176*43**4*21+7)*t1<F(1,10**5)
assert (14+7*F(1,3*10**10))/(1-F(1,3*10**10))<15
assert 2*F(22**3,3)+F(66**3,6)<60000
Q=sum(v*v for m,v in allout.items() if m not in ms)
assert sum(allout[m] for m in ms)==0
assert Q==F(127690999418161738628203,1301512594539892159224801)
assert 62*(17*60000+F(33**4,24))<10**8
for t in (t1,t2):
    a,b=-Q/2-10**8*t*t,-Q/2+10**8*t*t
    assert -F(49055,10**6)<a<b<-F(49054,10**6)
    print("strict t, actual log(K/K0)/(z*t^2) endpoints",float(t),float(a),float(b), "dimensionless log interval width",float((b-a)*t*t))
print("PASS two true native strict-branch row evaluations, verified remainder and charge-reflection geometry inputs")

