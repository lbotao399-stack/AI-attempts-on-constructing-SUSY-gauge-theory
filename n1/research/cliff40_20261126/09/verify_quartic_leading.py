"""Exact finite algebra replay, not a quantitative physical measure proof.

Tests a two-grade nonnegative budget and complete degree-four logarithm of
one normalized (nonuniform, positive) law on even Grassmann-valued marks.
All scalars are Python Fractions; the exterior algebra uses signed products
of ordered generator subsets.  Remainder grades (1,1) and (0,2) are priced
without independently projecting products or changing the law.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random


def clean(a):
    return {m: F(x) for m, x in a.items() if x}


def add(*args):
    out = {}
    for a in args:
        for m, x in a.items():
            out[m] = out.get(m, F(0)) + x
    return clean(out)


def mul_scalar(a, t):
    return clean({m: F(t) * x for m, x in a.items()})


def wedge(a, b):
    out = {}
    for m, x in a.items():
        for n, y in b.items():
            if m & n:
                continue
            inv = sum((n & ((1 << j) - 1)).bit_count()
                      for j in range(m.bit_length()) if (m >> j) & 1)
            k = m | n
            out[k] = out.get(k, F(0)) + (-1)**inv * x * y
    return clean(out)


def diff(a, b):
    return add(a, mul_scalar(b, -1))


def mean(law, values):
    assert sum(law) == 1 and all(w > 0 for w in law)
    assert len(law) == len(values)
    return add(*(mul_scalar(v, w) for w, v in zip(law, values)))


def covariance(law, a, b):
    return diff(mean(law, [wedge(x, y) for x, y in zip(a,b)]),
                wedge(mean(law,a), mean(law,b)))


def truncate(a, degree):
    return {k:v for k,v in a.items() if k.bit_count() <= degree}


def exp4(q):
    assert all(k.bit_count()==2 for k in q)
    return add({0:F(1)}, q, mul_scalar(wedge(q,q),F(1,2)))


def log4(f):
    assert f.get(0)==1
    q=diff(f,{0:F(1)})
    return truncate(add(q,mul_scalar(wedge(q,q),F(-1,2))),4)


g0,g1,g2,g3 = ({1<<k:F(1)} for k in range(4))
assert wedge(g0,g0)=={}
assert wedge(g1,g0)=={3:F(-1)}
assert wedge(wedge(g0,g2),wedge(g1,g3))=={15:F(-1)}
assert wedge(wedge(g1,g3),wedge(g0,g2))=={15:F(-1)}

# Projection retaining parity-even occupation of the {0,1} group keeps
# the product but annihilates the two odd-parity individual even marks.
# This guards against replacing a joint projection by separate averages.
def joint_project(a):
    return {m:x for m,x in a.items() if (m&3).bit_count()%2==0}

a=wedge(g0,g2); b=wedge(g1,g3)
assert joint_project(wedge(a,b)) == {15:F(-1)}
assert wedge(joint_project(a),joint_project(b)) == {}

# Negative control on the two-grade extraction: the R2>=R1 hypothesis matters.
r1,r2=F(3),F(2); cost=r2**2
assert 1>cost/(r1*r2)

rng=Random(208143)
Ngrade=0
for R1 in [F(1),F(3,2),F(2),F(5,2),F(4)]:
    for R2 in [F(1),F(3,2),F(2),F(5,2),F(4),F(8)]:
        if R2<R1:
            continue
        for trial in range(64):
            c={(i,j):F(rng.randrange(21),rng.randrange(1,8))
               for i,j in product(range(5),repeat=2)}
            budget=sum(x*R1**i*R2**j for (i,j),x in c.items())
            # check weighted bound independently with an extra budget slack
            C=budget+F(rng.randrange(7),11)
            assert c[1,1]+c[0,2] <= C/(R1*R2)
            assert (c[1,1]+c[0,2])*R1*R2 <= budget
            Ngrade+=1

pairs=[(1<<i)|(1<<j) for i,j in combinations(range(8),2)]
def random_quadratic():
    return clean({m:F(rng.randrange(-5,6),rng.randrange(1,7))
                  for m in rng.sample(pairs,5)})

Ncov=0
for npoints in [2,3,4,6]:
    for trial in range(64):
        raw=[F(rng.randrange(1,8),rng.randrange(1,8)) for _ in range(npoints)]
        law=[x/sum(raw) for x in raw]
        H=[random_quadratic() for _ in law]
        J=[random_quadratic() for _ in law]
        D=random_quadratic() # deterministic degree-two reference/contact
        E=[add(D,h,j) for h,j in zip(H,J)]
        # Direct finite log of the same normalized expectation.
        g=log4(mean(law,[exp4(x) for x in E]))
        g4={m:x for m,x in g.items() if m.bit_count()==4}
        HH=covariance(law,H,H); HJ=covariance(law,H,J); JJ=covariance(law,J,J)
        split=add(mul_scalar(HH,F(1,2)),HJ,mul_scalar(JJ,F(1,2)))
        assert g4==split
        assert diff(g4,mul_scalar(HH,F(1,2)))==add(HJ,mul_scalar(JJ,F(1,2)))
        assert joint_project(g4)==joint_project(split)
        Ncov+=1

# Negative control: covariance coefficients need not be nonnegative in
# an even exterior algebra, despite the scalar law being positive.
H=[{},add(a,b)]
assert covariance([F(1,2),F(1,2)],H,H)=={15:F(-1,2)}
# Changing normalized law changes the leading H-H term; same-law extraction
# must not substitute the pure-body law for the Pfaffian-tilted one.
assert covariance([F(1,3),F(2,3)],H,H)!=covariance([F(1,2),F(1,2)],H,H)

print(f"{Ngrade} exact weighted two-grade budget checks")
print(f"{Ncov} exact same-law quartic Grassmann logarithm/covariance checks")
print("wedge signs, joint-projection negative control, reversed-radius negative control, signed coefficient and altered-law negative controls passed")

# Exact adjoint rotations from rational unit quaternions via stereographic
# parametrization, including noncommuting reference rotations.  The
# transpose (not complex conjugate) is the literal reverse orientation.
def mt(M):
    return tuple(zip(*M))
def ma(M,N):
    return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(M,N))
def ms(M,z):
    return tuple(tuple(z*a for a in x) for x in M)
def mm(M,N):
    return tuple(tuple(sum(a*b for a,b in zip(x,y)) for y in mt(N)) for x in M)
def md(M,N):
    return ma(M,ms(N,-1))
I3=tuple(tuple(F(i==j) for j in range(3)) for i in range(3))

def rational_rotation(v):
    t=sum(x*x for x in v)
    a=(1-t)/(1+t)
    b,c,d=(2*x/(1+t) for x in v)
    assert a*a+b*b+c*c+d*d==1
    return ((1-2*(c*c+d*d),2*(b*c-a*d),2*(b*d+a*c)),
            (2*(b*c+a*d),1-2*(b*b+d*d),2*(c*d-a*b)),
            (2*(b*d-a*c),2*(c*d+a*b),1-2*(b*b+c*c)))

refs=[rational_rotation(v) for v in [(F(1,3),F(1,5),F(2,7)),
                                     (F(0),F(0),F(0)),
                                     (F(-1,7),F(2,11),F(1,2))]]
Nrot=Nrelative=0
wrong_reverse_detected=False
for v in product([F(-1,2),F(-1,7),F(0),F(1,9),F(2,3)],repeat=3):
    O=rational_rotation(v)
    assert mm(O,mt(O))==I3 and mm(mt(O),O)==I3
    D=md(O,I3)
    A=ms(md(D,mt(D)),F(1,2))
    S=ms(ma(D,mt(D)),F(1,2))
    assert mt(A)==ms(A,-1) and mt(S)==S
    assert S==ms(mm(D,mt(D)),F(-1,2))
    assert D==ma(A,S) and mt(D)==ma(ms(A,-1),S)
    Nrot+=1
    for X in refs:
        Y=mm(O,X)
        assert md(Y,X)==ma(mm(A,X),mm(S,X))
        reverse=md(mt(Y),mt(X))
        assert reverse==ma(mm(mt(X),ms(A,-1)),mm(mt(X),S))
        # A wrong right multiplication by the reversed replica cannot
        # replace the exact left multiplication for noncommuting rotations.
        wrong=mm(ma(ms(A,-1),S),mt(X))
        wrong_reverse_detected |= reverse != wrong
        Nrelative+=1
assert wrong_reverse_detected
print(f"{Nrot} exact rational orthogonal-defect checks, {Nrelative} relative forward/reverse checks; wrong-order negative control passed")
