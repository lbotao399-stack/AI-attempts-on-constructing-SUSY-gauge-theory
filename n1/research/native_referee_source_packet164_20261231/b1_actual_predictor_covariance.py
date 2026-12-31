from fractions import Fraction as F
from itertools import combinations
from random import Random

I=(F(1),F(0),F(0),F(0))
Z=tuple(F(0) for _ in range(4))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sc(c,a): return tuple(c*x for x in a)
def qmul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def adj(a): return (a[0],-a[1],-a[2],-a[3])
def prod(xs):
    z=I
    for x in xs:z=qmul(z,x)
    return z
def norm2(a):return sum(x*x for x in a)
def mean(xs):return sc(F(1,len(xs)),sumq(xs))
def sumq(xs):
    s=Z
    for x in xs:s=add(s,x)
    return s
def stere(a):
    s=sum(x*x for x in a)
    return ((1-s)/(1+s),)+tuple(2*x/(1+s) for x in a)
rng=Random(90125)
# Exact rational unit prefix means by constructing symmetric imaginary offset fluctuations.
for trial in range(240):
    qs=[stere(tuple(F(rng.randint(-5,5),19) for _ in range(3))) for _ in range(4)]
    yy=[]
    for k in range(4):
        y=stere(tuple(F(rng.randint(-9,9),37) for _ in range(3)))
        yy.append([y,adj(y)])
    cs=[y[0][0] for y in yy]
    H=[]
    for t in range(2):
        XX=[qmul(qmul(qmul(adj(prod(qs[:i])),yy[i][t]),prod(qs[:i])),qs[i]) for i in range(4)]
        assert all(norm2(x)==1 for x in XX)
        H.append(prod(XX))
    lhs=qmul(mean(H),adj(prod(qs)))
    rhs=sc(cs[0]*cs[1]*cs[2]*cs[3],I)
    for r in range(2,5):
        for idx in combinations(range(4),r):
            c=F(1)
            for i in range(4):
                if i not in idx:c*=cs[i]
            ds=[[sub(yy[i][t],sc(cs[i],I)) for i in idx] for t in range(2)]
            rhs=add(rhs,sc(c,mean([prod(d) for d in ds])))
    assert lhs==rhs
    for i in range(4):
        assert sum(norm2(sub(y,sc(cs[i],I))) for y in yy[i])/2==1-cs[i]**2
# Noncommuting counterexample, rational sin/cos exactly.
xx=stere((F(1,10),F(0),F(0))); y=stere((F(0),F(1,10),F(0)))
X=[]
for first, second in [(xx,y),(adj(xx),adj(y))]:
    X.append([first,second,qmul(adj(second),adj(first)),I])
assert all(prod(v)==I for v in X)
m=[mean([v[i] for v in X]) for i in range(4)]
assert m[0]==sc(xx[0],I) and m[1]==sc(y[0],I) and m[3]==I
assert m[2][3]==-xx[1]*y[2] and m[2][3]!=0
print("PASS 240 exact quaternion covariance ledgers + exact zero-loop variance counterexample",m[2])
