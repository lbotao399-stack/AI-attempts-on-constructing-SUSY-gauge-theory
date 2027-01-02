from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(1937)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def neg(a):return tuple(-x for x in a)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def randq():
    x,y,z=[F(rng.randrange(-3,4),7) for _ in range(3)];s=x*x+y*y+z*z
    return ((1-s)/(1+s),2*x/(1+s),2*y/(1+s),2*z/(1+s))
for _ in range(1200):
    a,b=randq(),randq()
    t=tuple([F(0)]+[F(rng.randrange(-3,4),5) for i in range(3)])
    u=mul(a,b)
    d1=mul(mul(t,a),b)
    d2=mul(a,mul(t,b))
    ad=mul(mul(a,t),inv(a))
    assert d1==mul(t,u)
    assert d2==mul(ad,u)
    # reverse directed two-child path, same physical raw insertion
    dinv1=neg(mul(mul(inv(u),d1),inv(u)))
    dinv2=neg(mul(mul(inv(u),d2),inv(u)))
    assert dinv1==mul(inv(b),neg(mul(inv(a),t)))
    assert dinv2==mul(neg(mul(inv(b),t)),inv(a))
    assert mul(dinv1,u)==neg(mul(mul(inv(u),t),u))
    assert mul(dinv2,u)==neg(mul(mul(inv(b),t),b))
count=1200*6
# True odd-root hard route injection including wrap and translated cut.
for N in (2,3,4,5):
    for cut in product([0,1],repeat=4):
        used={}
        for p in product(range(N),repeat=4):
            x=tuple((2*q+1+cut[i])%(2*N) for i,q in enumerate(p))
            for d in range(4):
                y=list(x);y[d]=(y[d]+1)%(2*N);y=tuple(y)
                for j,q in enumerate([x,y]):
                    key=(q,d)
                    assert key not in used
                    used[key]=(p,d,j)
        assert len(used)==8*N**4
        count+=len(used)
# Exact polynomial profile scaling h(a)=a chi(|a|²/t²) on interior.
# For any normalized physical path a=t*x(s), every Taylor coefficient
# of h is exactly t times a polynomial in the dimensionless x coefficients.
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def scale(a,c):return [x*c for x in a]
def pmul(a,b):
    q=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):q[i+j]+=x*y
    return q
for _ in range(300):
    t=F(rng.randrange(1,8),100)
    x=[[F(rng.randrange(-4,5),7) for _ in range(4)] for k in range(3)]
    a=[scale(v,t) for v in x]
    q=[F(0)];q1=[F(0)]
    for j in range(3):
        q=add(q,pmul(x[j],x[j]))
        q1=add(q1,scale(pmul(a[j],a[j]),1/t**2))
    # chi(z)=1-z² interior polynomial, not asserted as full smooth cutoff.
    chi=add([F(1)],scale(pmul(q,q),-1));chi1=add([F(1)],scale(pmul(q1,q1),-1))
    assert chi==chi1
    for j in range(3):assert pmul(a[j],chi1)==scale(pmul(x[j],chi),t)
    count+=4
print(f"PASS {count} exact rational hard-mark, odd-cut injection and normalized frozen-profile scaling identities")
