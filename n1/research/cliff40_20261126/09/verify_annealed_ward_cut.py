from fractions import Fraction as F
from itertools import product

m=0
for p,g,b in product(range(6),range(-5,6),range(-5,6)):
    p=F(p,5)
    M=max(abs(g),abs(b))
    delta=(1-p)*g+p*b-g
    assert delta==p*(b-g)
    assert abs(delta)<=2*M*p
    m+=1
l=0
for a,b,c,R,d in product(range(6),repeat=5):
    if R<=a and d<=a+b+c:
        assert F(d+R,2)<=a+b+c
        l+=1
u=0
for x,y,M in product(range(6),repeat=3):
    if x+y<=5:
        b,e=F(x,5),F(y,5)
        assert 2*M*b+2*M*e<=2*M*(b+e)
        u+=1
r=0
for beta in range(1,20):
    for p in range(beta+1):
        for s in map(F,range(5)):
            assert beta*p*s<=beta**3*s
            r+=1
print(f"PASS {m} exact mixture, {l} split length, {u} disjoint union, {r} rate budget cases")
