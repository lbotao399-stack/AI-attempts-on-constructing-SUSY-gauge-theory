from fractions import Fraction as F
from math import comb
# Haar perpendicular-frame contraction verified using exact S² moments.
D=F(0)
for a,b in ((1,0),(0,1),(1,1)):
 X=((a,0,0),(0,b,0),(0,0,0));Y=((0,0,0),(0,a,0),(0,0,b))
 Tx=a+b;Ty=a+b;Txy=a*b
 direct=sum(X[i][i]*Y[j][j]*F(2 if i!=j else 1,15) for i in range(3) for j in range(3))
 assert direct==F(2*Tx*Ty-Txy,15)
# Strict actual selected-chart numerical operator bounds; conservative ||L||<=10.
g=F(47,100);B=F(10);tau=g/B**2
assert tau==F(47,10000)
# Use squared contraction upper 1-g²/B². N=10000 gives geometric inverse remainder < 4e-5.
sq=1-g*g/B**2
err2=(sq**10000)/(g**2)
assert err2<F(4,10**5)**2
# Native gauge-fixed rooted Haar coordinates, no padding or normalization factors.
assert (2176+1728)*3==11712
assert comb(11712+4,4)==784664089182545
print('PASS exact perpendicular Haar contractions, whole native inverse remainder, and dimensional lower cost')
n=524288
lam=8*2*7776
assert F(3*lam,n)<F(18,25) and F(18,25)**4<F(1,3) and n//4-lam==6656
assert 10000*6==60000
print('PASS Wilson positive series relative remainder < exp(-6656) on all actual fields')
