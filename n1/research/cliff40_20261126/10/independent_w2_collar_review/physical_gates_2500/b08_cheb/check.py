from fractions import Fraction as F
V=36**4; d=12*V; L=124416
eta=F(1,12*V);rho=F(1,1200*V)
R=rho/(8*d);t=R/(2*eta)
assert t==F(1,1600*d)
u=R/rho
assert d*u/(2*(1-u))<F(1,8)
assert (1/(1-F(1,8))-1)<F(1,4)
assert 2*(8*L/rho)**2<10**32
K=8*10**12
assert K*t/2>53*F(2303,1000)
assert 4*10**32*F(1,10**53)/t<F(1,10**9)
assert 2*(K+1)*F(1,10**24)<F(2,10**11)
assert (4+eta+R)**2+4<F(20001,1000)
assert 12*V-2==20155390
print("PASS native AP mass pole radius, Chebyshev coefficient count, raw polynomial degree", R,t,K)
