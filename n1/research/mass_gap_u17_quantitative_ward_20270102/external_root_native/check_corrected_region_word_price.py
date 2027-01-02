from fractions import Fraction as F
from random import Random
from math import factorial
from itertools import product
r=Random(200708)
def prod(xs):
    z=F(1)
    for x in xs:z*=x
    return z
def ad_price():
    k=r.randrange(6); x=[F(r.randrange(-8,9),4) for _ in range(k)]
    b=[abs(y)+F(r.randrange(4),5) for y in x]
    return prod(x)/factorial(k),prod(b)/factorial(k),k
def insertion():
    a,b,k=ad_price();c,d,l=ad_price()
    new,old=F(r.randrange(-10,11),4),F(r.randrange(-10,11),4)
    pn,po=abs(new)+F(r.randrange(3),5),abs(old)+F(r.randrange(3),5)
    return (a*c*(new-old),b*d*(pn+po),k+l)
def price_word(n):
    items=[insertion() for _ in range(n)]
    den=prod(sum(p[2] for p in items[i:])+n-i for i in range(n))
    exact=prod(p[0] for p in items)/den
    price=prod(p[1] for p in items)/den
    # Independently integrate one monomial at a time from suffix.
    cc=F(1);d=0
    for a,_,k in reversed(items):
        d+=k+1;cc*=a/d
    assert exact==cc and abs(exact)<=price
    return exact,price
for _ in range(1000):
    a,b=price_word(r.randrange(8));c,d=price_word(r.randrange(8))
    routes=[ad_price() for _ in range(r.randrange(10))]
    e,f=prod(p[0] for p in routes),prod(p[1] for p in routes)
    assert abs(a*c*e)<=b*d*f
# Complete exact row/column after CAR branch for actual finite signed labels;
# bare both same-type and number mixed, with multiplicities.
for _ in range(100):
    q=[]
    slots=list(product((0,1),range(3)))
    kind=r.randrange(2)
    for i,j in product(range(3),repeat=2):
        for _p in range(2):
            if kind:xy=[((0,i),(1,j))]
            else:xy=[((0,i),(0,j)),((1,j),(1,i))]
            for x,y in xy:q.append((x,y,F(r.randrange(6),7)))
    row={s:F(0) for s in slots};col=dict(row)
    for x,y,a in q:
        for u,v in ((x,y),(y,x)):
            inp=(1-v[0],v[1]);row[u]+=a;col[inp]+=a
    # direct original slot-incidence count equals complete CAR route mass.
    for s in slots:
        assert row[s]==sum(a*((x==s)+(y==s)) for x,y,a in q)
        assert col[s]==row[(1-s[0],s[1])]
print('PASS 1000 exact actual word-price / independent suffix integrations; 100 complete CAR row/column incidence cases')
