"""Independent rational incidence, shell and entropy price checks."""
from fractions import Fraction as R
from itertools import product
q=R(22,25); a=R(107,250); rate=q*a
C=R(3,10)*(4/R(19,20))**2
B=lambda A: 4*A+C*(A+A*A)
assert 1+C/4<R(234,100)
assert B(R(7,3))<463*R(1,4)
assert B(R(127,15))<463
n=0
for r in range(1,5):
    for m in range(1,r+1):
        t=R(m,r)
        u=R(7,3)+(R(127,15)-R(7,3))*R(4*t-1,3)
        assert B(u)<463*t
        for d in range(1,25):
            for D in range(d,25):
                assert D*D+4*u*D*d+C*(R(D,2)+u*d)**2 <= R(234,100)*D*D+463*t*D*d
                n+=1
assert R(234,100)*R(3,5)/(4*R(27,100)*R(39,10))+R(463,2800)/R(27,100)<R(95,100)
assert (R(234,100)+481)*R(3,5)**2/(4*R(27,100)*R(39,10))<42
assert R(78,100)*a/4>R(8,100)
for k in range(1,500):
    for r in range(1,min(k,4)+1):
        t=R(k,r)
        assert t>=max(R(1),R(k,4))
        assert rate*t-R(37,100)*(t-1) > rate+R(6,1000)*(t-1) or t==1
assert 8*rate>3
print(f"{n} exact independent fractional electric prices; 1990 subset-rate guards; shell/global guard verified")
