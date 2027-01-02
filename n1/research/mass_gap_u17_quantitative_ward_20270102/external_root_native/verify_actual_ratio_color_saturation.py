from fractions import Fraction as F
from random import Random
from itertools import product
import cmath
rng=Random(5178)
def key(a):return (a[0],*(x for x,c in a[1]))
def fiber(a):return {(a[0],tuple(zip((x for x,c in a[1]),cs))) for cs in product(range(3),repeat=len(a[1]))}
def endpoints(a):return [a[1][0]] if a[0]=='l' else [a[1][0],a[1][-1]]
def sat(S):return set.union(*(fiber(a) for a in {key(a):a for a in S}.values())) if S else set()
for _ in range(250):
    S=set()
    for _ in range(rng.randrange(1,8)):
        n=rng.choice((1,3,4,5))
        S.add(('l' if n==1 else 'q',tuple((rng.randrange(5),rng.randrange(3)) for k in range(n))))
    T=sat(S)
    assert sat(T)==T
    assert {key(a) for a in S}=={key(a) for a in T}
    Z={i for a in S for i in endpoints(a)}
    Zfull={i for a in T for i in endpoints(a)}
    assert Zfull=={(x,c) for x,_ in Z for c in range(3)}
    for a in S:
        assert len(fiber(a))==3**len(a[1])
        assert all(key(b)==key(a) for b in fiber(a))
O=[[F(3,5),F(-4,5),F(0)],[F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(row,x) for row in A]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(row,col) for col in tr(B)] for row in A]
def prod(xs):
    r=F(1)
    for a in xs:r*=a
    return r
def vals(M,z,w):
    return [z[c[0]]*prod(A[c[j]][c[j+1]] for j,A in enumerate(M))*w[c[-1]]
            for c in product(range(3),repeat=len(M)+1)]
for _ in range(100):
    M=[[[F(rng.randrange(-3,4),7) for j in range(3)] for i in range(3)] for k in range(rng.randrange(2,5))]
    z=[F(rng.randrange(-3,4),7) for i in range(3)];w=[F(rng.randrange(-3,4),7) for i in range(3)]
    a=vals(M,z,w)
    b=vals([mm(mm(O,A),tr(O)) for A in M],mv(O,z),mv(O,w))
    assert sum(a)==sum(b)
    k=complex(.1,.025)
    assert abs(prod(cmath.exp(k*float(x)) for x in a)-cmath.exp(k*float(sum(a))))<1e-12
    assert abs(prod(cmath.exp(k*float(x)) for x in b)-cmath.exp(k*float(sum(a))))<1e-12
    assert abs(sum(a))**F(1,2)<=sum(abs(x)**F(1,2) for x in a)+1e-12
print('PASS 250 literal full ordered ratio color saturations (including repeated nodes), exact active endpoint cover and 100 arbitrary chain covariance/product checks')
