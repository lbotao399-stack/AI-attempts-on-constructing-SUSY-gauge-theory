from fractions import Fraction as F
from itertools import product
S=list(product((0,1),repeat=4))
def step(x,i):return tuple((v+(j==i))%2 for j,v in enumerate(x))
a,b,c,d=(0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0)
face={a,b,c,d}; flip={step(x,i) for x in (b,c) for i in (2,3)}
E=[(x,i,step(x,i)) for x in S for i in range(4)]
cross=[(x,i,y) for x,i,y in E if (x in flip)!=(y in flip)]
assert len(cross)==32 and sum(x in face or y in face for x,i,y in cross)==8
qlo=F(1893,100)/(2**48*F(18815,100)); qhi=F(1896,100)/(2**48*F(18811,100))
elo=F(1)-F(1,10**8); ehi=F(1)+F(1,10**8)
p0=elo*qlo/(1+elo*qlo); p1=ehi*qhi/(1+ehi*qhi)
assert F(35,10**17)<p0<p1<F(37,10**17)
delta=600*43**4*21*F(1,10**22)
u=128*delta
assert 1-u>elo and 1/(1-u)<ehi and 196*delta<F(1,10**9)
# Safe first-score input intervals read from the two verified standalone rational cubatures.
assert F(49,100)<F(24,1000)+F(479,1000)-F(2,10**9)
assert F(27,1000)+F(481,1000)+F(2,10**9)<F(52,100)
low=(1-p1)*F(49,100)**2-F(101,10000)-F(15,10000)-F(2,10**9)
high=F(52,100)**2+F(2,10**9)
assert F(22,100)<low<high<F(28,100)
assert F(96,10000)<F(97,10000)-F(1,10**9) and F(101,10000)+F(1,10**9)+p1*high<F(102,10000)
print("PASS actual exterior label odds multiplier 2^-48, odds bounds",float(p0),float(p1),"strict coefficient",float(low),float(high))

