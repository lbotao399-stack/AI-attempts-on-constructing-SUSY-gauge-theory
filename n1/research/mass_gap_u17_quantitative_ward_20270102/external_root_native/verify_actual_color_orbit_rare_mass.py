from fractions import Fraction as F
from random import Random
from math import factorial
rng=Random(751)
def prod(xs):
    r=F(1)
    for x in xs:r*=x
    return r
def mass(seq,chi):
    alive=F(1); out=[F(0)]*len(chi)
    for e in seq:
        out[e]+=alive*(1-chi[e]);alive*=chi[e]
    return out,alive
for _ in range(1000):
    chi=[F(rng.randrange(11),10) for i in range(7)]
    old=[rng.randrange(7) for _ in range(rng.randrange(30))]
    common=list(set(old)|{rng.randrange(7) for j in range(rng.randrange(5))})
    a,p=mass(old,chi);b,q=mass(common,chi)
    d=[y-x for x,y in zip(a,b)]
    assert p==prod(chi[e] for e in old) and q==prod(chi[e] for e in common)
    assert sum(a)==1-p and sum(b)==1-q and sum(d)==p-q
    assert all(abs(v)<=1 for v in d) and sum(abs(v) for v in d)<=2
    assert all(chi[i]!=1 or v==0 for i,v in enumerate(d))
K=6
def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(K+1)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
one=[F(1)]+[F(0)]*K
zero=[F(0)]*(K+1)
def jetmass(seq,chi):
    alive=one;out=[zero[:] for p in chi];bound=one
    for e in seq:
        out[e]=add(out[e],mul(alive,sub(one,chi[e])))
        alive=mul(alive,chi[e])
        bound=mul(bound,[F(1)]+[2*abs(x) for x in chi[e][1:]])
    assert all(sum(abs(x[k]) for x in out+[alive])<=bound[k] for k in range(K+1))
    return out,alive,bound
for _ in range(250):
    chi=[[F(rng.randrange(11),10)]+[F(rng.randint(-3,3),20) for j in range(K)] for e in range(4)]
    # a smooth plateau is represented by an exact constant jet.
    chi[0]=one
    old=[rng.randrange(4) for _ in range(rng.randrange(12))]
    common=list(set(old)|{0})
    a,p,A=jetmass(old,chi);b,q,B=jetmass(common,chi)
    delta=[sub(y,x) for x,y in zip(a,b)]
    assert delta[0]==zero
    for k in range(K+1):
        assert sum(x[k] for x in delta)==p[k]-q[k]
        assert sum(abs(x[k]) for x in delta)<=A[k]+B[k]
print('PASS 1000 exact grouped common-prefix masses and 250 exact sixth-order l1 jet bounds; plateau support')
