from fractions import Fraction as F
V=36**3; g=F(1,650); beta=8
assert F(2,36**2)-F(1,20155392)>g
L=4*216*(2*48*12*2/g+144*32/g**2)
assert L<1700000000000
C=F(1700000000000)*288*beta*V
assert C<F(1828*10**17)
x=F(5,10**10)
assert C*x**3<F(2285,10**11)<F(75,10**9)
t=F(1,10**22)
b=288*beta*V*t*t
k=b+b*b/2
assert k<1 and 20*k/(1-k)+L*t<F(1700000001,10**19)
e=F(171,10**12)
assert 4*20*e+2*e*e<F(1369,10**11)<F(75,10**9)
# Base AP inverse magnitude: each of either directed time shifts has entries |a^k/(1+a^36)|<1.
for m in (F(-1,20155392),F(0),F(1,20155392)):
    a=1+m
    assert all(a**k<1+a**36 for k in range(36))
print('PASS native theta interval, odd/even budgets and wedge arithmetic', L, C)
