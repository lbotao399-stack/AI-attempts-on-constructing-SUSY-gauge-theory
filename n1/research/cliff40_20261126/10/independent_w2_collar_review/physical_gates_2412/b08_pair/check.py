from fractions import Fraction as F
g=F(1,650); n=36; beta=8; V=n**3; d=12*n**4
A=16*d/g+24*beta*n**4
M=4*216*(2*192*12*(2/g)+2*48**2*(2/g)+4*48*12*(64/g**2)+144*(4096/g**3+128/g**2))
assert A<211000000000 and M<141000000000000000
t=F(1,10**17)
b=288*beta*V*t*t;k=b+b*b/2
e=(M/2+1700000000000*A)*t*t+20*k/(1-k)+182800000000000000000*t**3
assert e<F(36,10**12) and 80*e+2*e**2<F(289,10**11)
for w1,w2,f1,f2 in [(F(9,8),F(7,8),F(3,5),F(-2,3)),(F(1),F(1),F(-2),F(2))]:
    assert (w1*f1+w2*f2)/(w1+w2)==(f1+f2)/2+(f1-f2)/2*(w1-w2)/(w1+w2)
print('PASS native reflection constants, exact signed pair identity, wedge total', float(e))
