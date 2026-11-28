from fractions import Fraction as F
from itertools import product, combinations
ONE=(F(1),F(0))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a):return a[0],-a[1]
def neg(a):return -a[0],-a[1]
for n in (3,6):
    o=(0,0,0,0); mu=1; nu=2
    def d(x,i,s=1):
        y=list(x); y[i]=(y[i]+s)%n;return tuple(y)
    def build(q):
        z={(o,mu):q}
        for j in (0,2,3):
            z[d(o,j),mu]=ONE
            z[d(o,j,-1),mu]=neg(ONE)
        return z
    def pla(z,x,i,j):
        g=lambda t,k:z.get((t,k),ONE)
        return mul(mul(g(x,i),g(d(x,i),j)),
                   mul(inv(g(d(x,j),i)),inv(g(x,j))))
    def action(z):
        return sum(1-pla(z,x,i,j)[0] for x in product(range(n),repeat=4)
                   for i,j in combinations(range(4),2))
    y=d(o,nu)
    anchors=(y,d(y,mu,-1),d(y,nu,-1),d(d(y,mu,-1),nu,-1))
    mag=lambda z:sum(pla(z,x,mu,nu)[1] for x in anchors)/4
    for q in ((F(15,17),F(8,17)),(F(3,5),F(-4,5))):
        u,v=build(q),build(neg(q))
        assert action(u)==action(v)
        assert mag(v)==-mag(u) and mag(u)==q[1]/4
    print(f'N={n}: 2 exact zero-staple center pairs, Wilson action equal, magnetic clover flipped')
