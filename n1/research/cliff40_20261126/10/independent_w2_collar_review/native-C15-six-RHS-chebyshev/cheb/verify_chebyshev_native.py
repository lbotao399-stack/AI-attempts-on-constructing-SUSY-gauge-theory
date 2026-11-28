from fractions import Fraction as F
g=F(47,100); b=F(9)
q=(b-g)/(b+g)
assert q<F(901,1000)
for n,t in [(160,F(1,10**6)),(224,F(1,10**9)),(288,F(1,10**12))]:
 err=2*q**n/g
 assert err<t,(n,float(err))
 # normal eq uses one L and one L*, plus one RHS preprocessing application.
 print(n,float(err),6*(2*n+1))
print('PASS native certified sparse inverse and explicit complexity tally')
