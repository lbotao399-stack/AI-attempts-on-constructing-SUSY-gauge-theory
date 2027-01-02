from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(2411)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det(a,b,c):return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def q():return F(r.randint(-9,9),r.randint(1,9))
count=0
for _ in range(300):
    n=r.randrange(1,9)
    a=[tuple(q() for _ in range(3)) for _ in range(n)]
    sumv=tuple(sum(v[j] for v in a) for j in range(3))
    terms=[dot(x,y)/2 for x in a for y in a]
    assert sum(terms)==dot(sumv,sumv)/2
    # Exact sum of absolute pair products bounded by coordinate l1 envelope.
    assert sum(map(abs,terms))<=sum(sum(map(abs,v)) for v in a)**2/2
    b=[tuple(q() for _ in range(3)) for _ in range(4)]
    assert det(*b[:3])**2<=dot(b[0],b[0])*dot(b[1],b[1])*dot(b[2],b[2])
    for i,j,k,l in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        assert (dot(b[i],b[j])*dot(b[k],b[l]))**2<=dot(b[0],b[0])*dot(b[1],b[1])*dot(b[2],b[2])*dot(b[3],b[3])
    count+=6
# Exact H cardinal and average; C source has its own H already.
H=list(product(range(24),product([False,True],repeat=4)))
assert len(H)==384
assert sum(F(1,384) for _ in H)==1
def scalar(U,z): # z is current used draw, not actual output U
    return F(2)*U**2 + F(3)*U**3 - F(5)*U**4
for U in [F(0),F(1,10),F(2,10)]:
    assert len({scalar(U,F(i,10)) for i in range(-10,11)})==1
assert scalar(F(1,10),0)!=scalar(F(2,10),0)
print("PASS",count,"exact pair/color identities and bounds, 384 signed channel average, held-output dependence")
