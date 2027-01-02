"""Exact rational matrix product pricing and sup-versus-sum diagnostic."""
from fractions import Fraction as F
from random import Random
r=Random(20270102)
I=((F(1),F(0)),(F(0),F(1)))
def mul(a,b):return tuple(tuple(sum(a[i][h]*b[h][j] for h in range(2)) for j in range(2))for i in range(2))
def scale(c,a):return tuple(tuple(c*x for x in t) for t in a)
def sub(a,b):return tuple(tuple(x-y for x,y in zip(s,t))for s,t in zip(a,b))
def norm(a):return max(sum(abs(x) for x in t) for t in a)
def prod(xs):
    out=F(1)
    for x in xs:out*=x
    return out
def mp(xs):
    out=I
    for x in xs:out=mul(out,x)
    return out
rot=[I,((F(0),F(1)),(F(-1),F(0))),((F(-1),F(0)),(F(0),F(-1)))]
for _ in range(1000):
    n=r.randrange(1,8); b=[F(r.randrange(-3,4),4) for i in range(n)]; c=[F(r.randrange(-3,4),4) for i in range(n)]
    u=[r.choice(rot) for i in range(n)]; v=r.choice(rot)
    actual=mp([scale(z,t) for z,t in zip(b,u)])
    ref=scale(prod(c),v)
    price=norm(sub(mp(u),v))*abs(prod(c))+sum(prod(map(abs,b[:h]))*abs(b[h]-c[h])*prod(map(abs,c[h+1:])) for h in range(n))
    assert norm(sub(actual,ref))<=price
    k=r.randrange(n);c[k]=F(0)
    marked=norm(scale(b[k],u[k]))*prod(abs(b[h]) for h in range(n) if h!=k)
    assert norm(actual)<=marked
rows=[[F(int(i==j)) for j in range(10)]for i in range(10)]
assert max(map(sum,rows))==1 and sum(map(max,zip(*rows)))==10
print('PASS 1000 exact rational grouped product prices; diagonal sup/sum counterexample')
