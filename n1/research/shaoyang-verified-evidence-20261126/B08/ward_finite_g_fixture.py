from fractions import Fraction as Q
u,v=Q(1,8122),Q(1,40)
eps=Q(1,20)
assert (v+203*u)/(1-u)==eps
assert v+(203+eps)*u==eps and 0<u<1
assert 42**4==3111696 and 9*(42**4-1)==28005255
assert 4*Q(1,21)**2==Q(4,441)
assert 20*42**4==62233920 and 20*42**5==2613824640
for r0,sqrt_g in [(Q(1,2),Q(1,4)),(Q(1,10),Q(1,100)),(Q(1,3),Q(1,3))]:
    g=sqrt_g**2
    cost=r0-sqrt_g+Q(1,2)-g/(2*r0**2)
    assert 0<=cost<r0+Q(1,2)
    cost2=Q(1,4)*(1-(g/r0**2)**2)
    assert 0<=cost2<Q(1,4)
print("PASS: exact N42 relative source/vacuum division budget and radial r+q/q² integral margins")
