# Exact 1-variable polynomial Wick check of the complete pure-gauge
# and occupied algebra before the independent color tadpole cancellation.
from fractions import Fraction as F
import math,random
rng=random.Random(20270102)
def E(P,c):
    return sum(v*(0 if k%2 else F(math.prod(range(1,k,2)))*c**(k//2)) for k,v in enumerate(P))
def mul(P,Q):
    z=[F(0)]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q):z[i+j]+=x*y
    return z
def cov(P,Q,c):return E(mul(P,Q),c)-E(P,c)*E(Q,c)
for _ in range(400):
    b=F(rng.randrange(1,12));C=F(rng.randrange(1,9),11);c=C/b
    p=[F(rng.randrange(-10,11),7) for j in range(4)]
    q=[F(rng.randrange(-10,11),9) for j in range(5)]
    j2=[F(rng.randrange(-10,11),5) for j in range(3)]
    w1=[F(rng.randrange(-10,11),3) for j in range(2)]
    w2=[F(rng.randrange(-10,11),3) for j in range(3)]
    p0,lam,t2,t3=p[0],p[1],2*p[2],6*p[3]
    q0,u2,u4=q[0],2*q[2],24*q[4]
    # Before scalar color removes one adjoint tadpole.
    direct=b*(E(p,c)+E(q,c))+E(j2,c)-b*b*cov(p,p,c)/2
    exp=(b*(p0+q0-C*lam**2/2)+C*t2/2+
        j2[0]+C*u2/2-C*C*t2*t2/4-C*C*lam*t3/2+
        (u4*C*C/8+j2[2]*C-F(5,24)*t3*t3*C**3)/b)
    assert direct==exp
    o=E(w1,c)+E(w2,c)-b*cov(w1,p,c)+cov(w1,w1,c)/2
    ee=w1[0]+w2[0]-w1[1]*C*lam+(2*w2[2]*C+w1[1]**2*C-w1[1]*C*C*t3)/(2*b)
    assert o==ee
print('PASS 400 exact full scalar and mixed Wick expansions including all uncancelled tadpole factors')
