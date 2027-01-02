# Exact unit quaternions in a noncommuting rational subgroup.
from fractions import Fraction as F
import random
rng=random.Random(20270102)
def mul(p,q):
    a,b,c,d=p;e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(p):return (p[0],-p[1],-p[2],-p[3])
one=(F(1),F(0),F(0),F(0))
gens=[(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(8,17),F(0),F(0),F(15,17))]
def rnd():
    p=one
    for _ in range(rng.randrange(1,5)):
        q=rng.choice(gens)
        p=mul(p,q if rng.randrange(2) else inv(q))
    return p
def comp(p,q,r):return mul(mul(p,q),r)
for _ in range(200):
    n=rng.randrange(2,8);g=[rnd() for i in range(n)]
    P=[one]+[rnd() for i in range(n-1)]
    Q=[one]+[rnd() for i in range(n-1)]
    gp=[comp(g[i],P[i],inv(Q[i])) for i in range(n)]
    assert gp[0]==g[0]
    H=[comp(inv(g[0]),g[i],P[i]) for i in range(n)]
    HH=[comp(inv(gp[0]),gp[i],Q[i]) for i in range(n)]
    assert H==HH
    for i in range(n):
        for j in range(n):
            for o in range(4):
                T=rnd()
                W=comp(P[i],T,inv(P[j]));Wp=comp(Q[i],T,inv(Q[j]))
                assert comp(g[i],W,inv(g[j]))==comp(gp[i],Wp,inv(gp[j]))
                assert comp(H[i],T,inv(H[j]))==comp(HH[i],T,inv(HH[j]))
print('PASS 200 exact noncommuting quaternion preliminary changes, all pair/connector products')
