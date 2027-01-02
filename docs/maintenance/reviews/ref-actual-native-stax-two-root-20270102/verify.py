from fractions import Fraction as F
from itertools import product
# polynomial convolution in even dual markers, preserving actual distinct positions
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e,a*f+b*e,a*g+c*e,a*h+b*g+c*f+d*e
def check(xs):
    out=(F(1),F(0),F(0),F(0))
    for x in xs:out=mul(out,x)
    one=sum(x[3]*prodv(z[0] for i,z in enumerate(xs) if i!=j) for j,x in enumerate(xs))
    two=sum(x[1]*y[2]*prodv(z[0] for i,z in enumerate(xs) if i!=j and i!=k)
        for j,x in enumerate(xs) for k,y in enumerate(xs) if j!=k)
    assert out[3]==one+two
def prodv(xs):
    p=F(1)
    for x in xs:p*=x
    return p
cases=[(F(0),F(2),F(3),F(5)),(F(2),F(-1),F(0),F(7,3)),(F(-3),F(1,4),F(-8,5),F(0))]
n=0
for k in range(8):
    for xs in product(cases,repeat=k):
        check(xs);n+=1
print('PASS mixed leaf polynomial cases',n)
