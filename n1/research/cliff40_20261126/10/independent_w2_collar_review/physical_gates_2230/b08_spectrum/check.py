from fractions import Fraction as F
for a,b in ((F(2),F(1)),(F(1),F(2)),(F(3,2),F(3,2)),(F(4,5),F(8,5))):
 u=a*b**5;v=a**5*b
 assert (u-v)/(u+v)==(b**4-a**4)/(b**4+a**4)
 assert abs(u-v)<=u+v
f=F(17,32);t=F(15,17)
assert f*t-(1-f)==0
assert F(54,100)*t-(1-F(54,100))>0
print('PASS native AP spectral contrast, gap-ratio threshold 2 and 17/32 transition share')
