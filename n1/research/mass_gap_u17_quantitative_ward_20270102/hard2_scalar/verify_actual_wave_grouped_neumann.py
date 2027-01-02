"""Exact noncommuting rational labels and subset-price algebra for actual wave shape."""
from fractions import Fraction as F
from random import Random
from itertools import product
R=Random(20270102)
I=((F(1),F(0)),(F(0),F(1)))
Z=((F(0),F(0)),(F(0),F(0)))
def mul(a,b):return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def add(a,b):return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))
def scale(s,a):return tuple(tuple(s*a[i][j] for j in range(2)) for i in range(2))
def sub(a,b):return add(a,scale(-1,b))
def prod(a):
    v=I
    for x in a:v=mul(v,x)
    return v
def mat():return tuple(tuple(F(R.randrange(-7,8),29) for _ in range(2)) for _ in range(2))
# Rational orthogonal noncommuting 2x2 reflections/rotations serve solely as noncommuting label diagnostics.
Ts=[I,((F(3,5),F(-4,5)),(F(4,5),F(3,5))),((F(1),F(0)),(F(0),F(-1)))]
assert mul(Ts[1],Ts[2])!=mul(Ts[2],Ts[1])
checks=expands=0
for _ in range(300):
    m=R.randrange(1,8);u=F(10+R.randrange(-3,4),10) # exact exp(z/2) proxy
    Es=[]; pieces=[]; true=[]
    for i in range(m):
        k=R.randrange(3);F0=scale(F(R.randrange(-9,10),17),I);T=R.choice(Ts);raw=mat()
        E0=sub(mul(F0,T),raw);E=sub(mul(F0,T),scale(u**k,raw));ef=scale(1-u**k,F0)
        assert E==add(mul(ef,T),scale(u**k,E0));checks+=1
        true.append(E);pieces.append((mul(ef,T),scale(u**k,E0)));Es.append(E0)
    q=Z; nonempty=Z
    for sel in product((0,1),repeat=m):
        v=prod([pieces[i][sel[i]] for i in range(m)]);q=add(q,v)
        if any(sel):nonempty=add(nonempty,v)
    assert prod(true)==q
    pure=prod([x[0] for x in pieces])
    assert sub(prod(true),pure)==nonempty;expands+=1
# Exact combinatorial price count for mixed proper nonempty J: reserve two distinct positions.
prices=0
for m in range(2,15):
    for _ in range(30):
        eps=F(R.randrange(1,20),100); F0=F(R.randrange(1,20),20);d=F(R.randrange(1,10),20);z=F(R.randrange(1,10),100)
        if z>d:continue
        # sum of all proper nonempty subsets, exact closed expression
        actual=(eps+z*F0)**m-eps**m-(z*F0)**m
        bound=m*(m-1)*z*eps*F0*(eps+d*F0)**(m-2)
        assert actual<=bound;prices+=1
print(f'PASS {checks} exact noncommuting residual identities, {expands} ordered subset expansions, {prices} rational mixed subset prices')
