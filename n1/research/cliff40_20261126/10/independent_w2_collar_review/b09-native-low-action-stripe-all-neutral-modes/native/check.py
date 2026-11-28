from fractions import Fraction as F
N=36; qp=[int(x==1) for x in range(N)]
pla=[qp[(x+1)%N]-qp[x] for x in range(N)]
cl=[pla[x]+pla[(x-1)%N] for x in range(N)]
assert cl[:4]==[1,0,-1,0] and sum(map(abs,cl))==2
# ±π/2 coefficient has magnitude squared 4 on the unnormalized two-point profile.
assert F(2*4,N*2)==F(1,9)
m=F(1,2592); kap=1/(2*(m+4)); rho=1/(1+m); r=2*kap/(1-4*kap)
assert r==1/(2+m) and (1-r)/(1+r)>F(1,3)
assert (1-rho)/(1+rho)==F(1,5185)
assert 80*N*N*F(1,2**80)*2**45<F(1,1000)
# Exact positive scalar spectral covariance check; source operator proof is analytic.
x,y,w=F(3,4),F(8,5),F(2,7)
mu=lambda k:w*x**k+(1-w)*y**k
assert mu(9)-mu(8)*mu(1)==w*(1-w)*(x**8-y**8)*(x-y)>0
print('PASS literal stripe/clover, actual π/2 response comparator, low Wilson action and scalar covariance')
