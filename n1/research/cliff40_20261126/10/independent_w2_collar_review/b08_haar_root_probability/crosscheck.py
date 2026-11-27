from fractions import Fraction as Q
from collections import Counter
from math import factorial,log10,lgamma,log
# Scalar half-Laplacian reciprocal diagonal via polynomial convolution.
h=Counter({0:1})
for _ in range(4):
 nxt=Counter()
 for s,c in h.items():
  for t,w in ((0,1),(1,2),(3,2),(4,1)):nxt[s+t]+=c*w
 h=nxt
assert h.pop(0)==1
green=sum((Q(2*c,t) for t,c in h.items()),Q(0))/1296
assert green==Q(141200561,467026560)
for a,b,eps,exponent in [(Q(1,60),Q(1,36)-Q(1,10000),Q(1,256),8716),
                        (Q(1,59),Q(1,36)-Q(1,80000),Q(59,15552),8773)]:
 cap=Q(1,2592);V=1296;E=5184
 assert b>a and b*b<=(1-2*cap)/V and (b-a)**2>=cap*green
 k=(16/eps**2).__floor__()
 t=(Q(1,36)/a+2*eps*72)**2/4
 num=k**V*t.numerator**E;den=t.denominator**E*factorial(E)
 z=V*log10(k)+E*log10(float(t))-lgamma(E+1)/log(10)
 print('a',a,'eps',eps,'log10',z,'hard bound requested',exponent, 'passes',num*10**exponent<den)
 assert num*10**exponent<den

