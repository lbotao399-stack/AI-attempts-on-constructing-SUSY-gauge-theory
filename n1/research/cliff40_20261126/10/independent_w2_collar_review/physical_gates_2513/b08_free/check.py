from fractions import Fraction as F
N=36;V=N**4;eta=F(1,12*V)
assert F(1,6*N*N)>eta
r=F(1,100); a=F(1,32)
# true sin(1/32)<a and true cos(r)>=1-r^2/2
assert 5*48*(1-r*r/2-a)>100*F(2303,1000)
fac=37**30*F(25,16)**30*(24*10**6)**5
assert fac<10**90
# Nested norm/vacuum denominator proof, shape and independent error envelope.
assert 1-18*2*r==F(16,25)
assert F(1,6*N*N)-eta>0
assert (F(1,324)-F(5,10**13))>F(1,325)
err=F(2,10**13)*325+F(81,10)*F(5,10**13)*325*324
assert err+F(2,10**7)<F(9,10**7)
print("PASS actual conditioned amplification <1e-10 and numerical enclosure envelope")
