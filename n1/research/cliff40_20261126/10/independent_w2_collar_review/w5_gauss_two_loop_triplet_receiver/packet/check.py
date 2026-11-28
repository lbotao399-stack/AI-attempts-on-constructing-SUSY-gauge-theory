from fractions import Fraction as F
from itertools import product
D=[tuple(F(s if i==j else 0) for i in range(4)) for j,s in product(range(4),(-1,1))]
G=D+[(F(3,5),F(4,5),0,0),(F(12,13),0,F(5,13),0)]
def quat(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def zz(a,b):return quat(a,b)[0]
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def pair(s,a,b):return zz(s,a)*zz(s,b)
for a,b in product(G,repeat=2):
    s0=zz(a,inv(b))/4
    assert sum(pair(s,a,b) for s in D)/8==s0
    for q in G:
        exact=pair(q,a,b)
        assert abs(exact-s0)<=F(3,4)
        for r in [F(0),F(1,3),F(9,10),F(1)]:
            cond=r*exact+(1-r)*sum(pair(quat(n,q),a,b) for n in D)/8
            assert cond-s0==r*(exact-s0)
            for theta in [F(-4,3),F(0),F(4,3)]:
                assert 1+theta*(exact-s0)>=0
print("PASS 100 singlet contractions and 4000 exact triplet overlap/channel controls")
