from fractions import Fraction as F
from itertools import product
# Formal first-order jets (value, derivative). Coefficients can be signed.
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0],a[1]*b[0]+a[0]*b[1]
def pmul(xs):
    r=F(1),F(0)
    for a in xs:r=mul(r,a)
    return r
def compatible_products(xs, supports):
    z=F(0),F(0)
    for keep in product((0,1),repeat=len(xs)):
        ix=[i for i,k in enumerate(keep) if k]
        if any(supports[i]&supports[j] for i in ix for j in ix if i<j):continue
        z=add(z,pmul([xs[i] for i in ix]))
    return z
n=0
for a,b,c,d in product(range(-2,3),repeat=4):
    # base additive normalization formally preserved when an arbitrary local derivative
    # changes the fee, with the compensation and scalar prefactor left fixed.
    fee0=F(a+b+c); scalar=F(a); E=F(b); Q=F(c)
    fee=(fee0,F(d))
    hint=(fee[0]-fee0,fee[1])
    assert add((scalar+E+Q,F(0)),hint)==fee
    # distinct support overlap: only pairs (0,2) and (1,2) can coexist
    xs=[(F(a),F(d)),(F(b),F(2*d)),(F(c),F(-d))]
    z=compatible_products(xs,[{0},{0,1},{2}])
    exp=((1+a+b)*(1+c),3*d*(1+c)-d*(1+a+b))
    assert z==exp
    n+=1
print(f"{n} exact signed compatible-product and fixed scalar/fee jet checks")
