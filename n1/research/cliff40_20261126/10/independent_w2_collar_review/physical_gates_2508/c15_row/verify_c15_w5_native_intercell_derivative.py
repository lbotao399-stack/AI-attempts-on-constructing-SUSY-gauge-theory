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

lam=F(60712681349,380279516283)
assert dot((0,0,0))==lam>F(3,20) and sum(v for v,s in out)==1
assert out[-1]==(lam,(0,0,0)) and out[-2][0]<lam
n=43**4; R=21; h=F(1,10**22)
M=176*n*R+8*R
assert 16*R*h<F(1,512*n*n)
assert 88*n*R*h+3*h < F(1,2)
assert M**3*h*h<lam/2
assert 4*8*F(1,1728)==F(1,54)
print("PASS exact original single-link route derivative, strict local mixed orientation bounds, bisection loss")

