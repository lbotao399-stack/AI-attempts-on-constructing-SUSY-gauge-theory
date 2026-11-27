from fractions import Fraction as F
p=6*6**4; eta=F(1,41472); rho=F(1,10**7)
assert p==7776
q=F(p,p-1)*((4+eta)**2+4)
assert p*p*q**(p-1)<10**(2*5063)
assert F(271829,100000)**128 < 4*10**55
R=p/rho
assert R==77760000000
negative=F(4,10**439)
tail=F(4,10**428)
assert F(4*10**55,10**(14770-5063-9224))==tail
s=1-2*negative; K=2*negative*(1-negative)/s
bound=2*R*(K+K*K)+(1-negative)/s**2*tail
assert F(1644,10**430)<bound<F(165,10**429)
# free AP identity field: 1-sqrt(3)/2 > eta, exact squared check
assert (1-eta)**2>F(3,4)
print('PASS raw cofactor <1e5063; R=77760000000; tail <4e-428; conditional covariance error <1.65e-427 * osc(Q)')
