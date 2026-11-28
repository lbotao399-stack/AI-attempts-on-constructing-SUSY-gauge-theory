from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(19)
for k in range(1201):
    m,c1,c2,b1,b2,t1,t2=[F(r.randrange(-40,41),r.randrange(1,20)) for i in range(7)]
    D=c1*t2-c2*t1
    R=b1*t2-b2*t1
    s1=-m*c1-b1;s2=-m*c2-b2
    off1,off2=F(k,13),F(-k,17)
    lo1,hi1,lo2,hi2=off1-s1,off1+s1,off2-s2,off2+s2
    z1,z2=(hi1-lo1)/2,(hi2-lo2)/2
    assert z1==s1 and z2==s2 and z2*t1-z1*t2-m*D==R
    q=F(k+1,27)
    assert (q*b1)*(q*t2)-(q*b2)*(q*t1)==q*q*R
    assert (q*c1)*(q*t2)-(q*c2)*(q*t1)==q*q*D
print("PASS 1201 exact raw defect routing, common-scaling and alternative finite stencil controls")
