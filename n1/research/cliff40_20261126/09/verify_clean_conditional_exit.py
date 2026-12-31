from fractions import Fraction as F
from random import Random
rng=Random(143)
for _ in range(1000):
    p=F(rng.randrange(1,20),7); t=F(rng.randrange(1,20),100); C=F(rng.randrange(1,80),7)
    s=t/(2*C); w=s+F(rng.randrange(0,10),1000)
    c=min(1,p)/(8*C*C); price=min(1,p)*w*w/2
    assert price>=c*t*t
    K=F(rng.randrange(1,20),3); v=rng.randrange(1,30); delta=F(1, rng.randrange(5,40))
    c=16*K*v*delta**2
    so=delta*t*F(rng.randrange(0,11),10)
    eps=delta*t*F(rng.randrange(0,11),10)
    assert K*v*(so+eps)**2<=c*t*t/4
    den=F(rng.randrange(1,100)); num=F(rng.randrange(0,100))
    lower=den*F(rng.randrange(1,11),10); upper=num+F(rng.randrange(0,100))
    assert num/den<=upper/lower
    gap=F(rng.randrange(1,100))
    trial=gap*F(rng.randrange(0,11),40)
    entropy=gap*F(rng.randrange(0,11),40)
    assert -gap+trial+entropy<=-gap/2
print('PASS 1000 exact witness-price, nested trial, positive denominator and exponent reserve checks')
