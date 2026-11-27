from fractions import Fraction as F
from itertools import product
r=F(210125,13745586176)
kappa=r/(2*(1+2*r)**2)
a,j=F(1023,1025),F(15,17)
d=a*j*(1-a*a)/(1+j*a*a)
c=j*(1-a*a)**2/(1+j*a*a)**2
assert d==F(392832,214984525) and c==F(835584,219956435405)
assert d*d/c==F(3139587,3572125)
def orbit(J):
    w={(s,t):F(2)**(5*s+5*t+J*s*t) for s,t in product((-1,1),repeat=2)}
    norm=sum(w.values())
    es=sum(s*v for (s,t),v in w.items())/norm
    et=sum(t*v for (s,t),v in w.items())/norm
    cov=sum(s*t*v for (s,t),v in w.items())/norm-es*et
    return -es,-et,cov
pplus,pminus=orbit(2),orbit(0)
assert pminus[0]-pplus[0]==pminus[1]-pplus[1]==d and pplus[2]-pminus[2]==c
gap=kappa*(c-d*d)
separate=kappa*(1-4*r/(1+2*r))*d*d
assert gap>0 and separate>0
for ratio in (r/2,r,2*r):
    p=ratio/(1+ratio)
    expect=lambda f:(1-p)*f(0,*pplus)+p*f(1,*pminus)
    cov=expect(lambda f,s,t,c:f*c)-expect(lambda f,s,t,c:f)*expect(lambda f,s,t,c:c)
    cum=expect(lambda f,s,t,c:(f-p)*(s-pplus[0]-p*d)*(t-pplus[1]-p*d))
    assert cov==-p*(1-p)*c and cum==p*(1-p)*(1-2*p)*d*d
    assert cov+cum<=-gap and cum>=separate
print("PASS actual flat orbit data, opposite cumulant sign, strict total margin:",float(gap),float(separate))

