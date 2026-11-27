from fractions import Fraction as F
from itertools import product
eps=F(1,10**487); b=F(1,10**484);C=1412*10**7
er=b/(1-eps)
assert (b+C*eps)/(1-2*eps)<F(1413,10**480)
Derr=4*C*er+2*er**2
assert Derr<F(565,10**476)
# Actual wedge error: rectangle endpoints cover every bilinear perturbation.
w=lambda a,b:a[0]*b[1]-a[1]*b[0]
a=(F(2),F(-3)); t=(F(4),F(1)); e=F(1,7)
for sig in product((-1,1),repeat=4):
 x=tuple(a[i]+e*sig[i] for i in range(2)); y=tuple(t[i]+e*sig[2+i] for i in range(2))
 assert abs(w(x,y)-w(a,t))<=e*(sum(map(abs,a))+sum(map(abs,t)))+2*e*e
print('PASS raw two-copy D or B tail <5.65e-474; normalized linear leakage <1.413e-477')
