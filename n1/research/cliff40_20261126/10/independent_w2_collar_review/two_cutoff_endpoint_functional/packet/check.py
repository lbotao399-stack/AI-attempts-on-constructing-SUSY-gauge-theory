from fractions import Fraction as F
from itertools import product
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def func(x):
    z,n1,n2,n12=x
    return n12/z-n1*n2/z**2
def weights(x,y):
    z,n1,n2,n12=x
    Z,N1,N2,N12=y
    return (-n12/(z*Z)+n1*n2*(Z+z)/(z*z*Z*Z), -N2/(Z*Z), -n1/(Z*Z), 1/Z)
def sub(a,b):return tuple(y-x for x,y in zip(b,a))
w0,w1=(1,-1),(2,-1);r0,r1=(2,1),(1,1)
assert dot(w0,r0)==dot(w1,r1)==1 and dot(w0,r1)==0
count=0
for x0,x1 in product((F(-2),F(1,2),F(1),F(2)),repeat=2):
    o=(x0,F(-3),F(2),F(7)); z=(x1,F(1),F(5),F(-2))
    u=(F(0),F(0),F(1),F(5)); v=(x1,F(1),F(5),F(8))
    W=weights(o,z)
    assert func(z)-func(o)==sum(dot(W, sub(b,a)) for a,b in ((o,u),(u,v),(v,z)))
    count+=1
assert count==16
print("16 exact endpoint-functional telescopes through zero hybrids; literal normalized hybrid undefined")
