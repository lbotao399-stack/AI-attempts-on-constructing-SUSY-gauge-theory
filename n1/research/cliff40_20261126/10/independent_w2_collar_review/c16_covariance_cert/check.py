from fractions import Fraction as F
from itertools import product
G=range(8)
def w(x):
    return [sum((-1)**bin(i&j).count("1")*v for j,v in enumerate(x)) for i in G]
p=[1,0,1,-1,0,0,0,1];q=[-1,1,0,1,0,0,-1,1]
P,Q=w(p),w(q)
assert sum(F(x*x,8) for x in P)==sum(x*x for x in p)
assert sum(abs(F(x*y,8)) for x,y in zip(P,Q))<=8
rows=[(-2,-1),(1,0),(2,2),(-1,-1)]
E=lambda z:(lambda a:sum(a,F())/len(a))(list(z))
s,t=zip(*rows); cov=E(a*b for a,b in rows)-E(s)*E(t)
assert E(F((a-c)*(b-d),2) for (a,b),(c,d) in product(rows,repeat=2))==cov
# Shared contact cancels character contrasts, but counts eight-fold in total trace.
c=F(3,7); a=[F(x,8) for x in P]
assert (c+a[0])-(c+a[4])==a[0]-a[4]
assert sum(c+x for x in a)==8*c+sum(a)
# Negative trace and negative diagonals do not prevent positive worst mode.
assert sum((-3,1))==-2 and max(-3,1)==1
# Complex Hermitian radius sqrt(3^2+4^2)/10 = 1/2.
rho=F(1,2)
hi=[F(-3,4),F(-2,3)];lo=[F(-1),F(-1)]
assert max(x+rho for x in hi)<0
assert min(x-rho for x in lo)<max(x+rho for x in hi)
print('PASS parseval share, paired covariance, contact reuse, Hermitian interval and trace-vs-mode counterexample')
