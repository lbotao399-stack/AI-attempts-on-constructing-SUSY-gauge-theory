"""Exact quaternions for the wrap change, character counts and repair signs."""
from functools import reduce
from itertools import combinations, product
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions required")


def mul(q, r):
    a,b,c,d = q
    e,f,g,h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def word(*entries):
    return reduce(mul, entries)


def signed(q, s):
    return tuple(x*s for x in q)


one = (1,0,0,0)
X = (0,1,0,0)
Y = (0,0,1,0)
Z = (0,0,0,1)
A,B,C,D = (3,4,0,0), (1,-2,2,4), (5,0,12,0), (0,4,-4,7)
# Denominators of the four unit quaternions are common to both products.
assert [mul(q, inv(q)) for q in (A,B,C,D)] == [signed(one, n*n) for n in (5,5,13,9)]
images = {}
checks = defects = 0
for u,v in product(range(16),repeat=2):
    rotations = [mul(X if u >> i & 1 else one, Y if v >> i & 1 else one) for i in range(4)]
    b = 0
    for l,(i,j) in enumerate(combinations(range(4),2)):
        U,V = rotations[i],rotations[j]
        sign = word(U,V,inv(U),inv(V))[0]
        assert sign in (-1,1)
        b += (sign < 0) << l
        for w1,w2 in product((0,1),repeat=2):
            R,S = U if w1 else one,V if w2 else one
            period = word(A,R,B,S,inv(R),inv(C),inv(S),inv(D))
            cover = word(A,R,B,inv(R),S,inv(C),inv(S),inv(D))
            assert period == signed(cover,sign**(w1*w2))
            defects += (period != cover)
            checks += 1
    chars = []
    for color in (X,Y,Z):
        chi = 0
        for i,T in enumerate(rotations):
            q = word(T,color,inv(T))
            assert q in (color, signed(color,-1))
            chi += (q != color) << i
        chars.append(chi)
    assert chars == [v,u,u^v]
    periodic = 15 in chars
    if b:
        assert len(set(chars)) == 3 and 0 not in chars
        assert images.setdefault(b, periodic) == periodic

def parity(b):
    return sum((b>>i&1)*(b>>(5-i)&1) for i in range(3)) % 2

assert set(images) == {b for b in range(1,64) if not parity(b)}
assert sorted(b for b,r in images.items() if r) == [7,25,30,42,45,51,52]
assert sum(not r for r in images.values()) == 28 and defects > 0
print("256 deck choices",checks,"wrap products",defects,"corrections, 28 gapped, 7 periodic color, 28 odd")


def fix(edges):
    z = [1]
    for q in edges:
        first = next(x for x in q if x)
        z.append(z[-1]*(1 if first>0 else -1))
    return z

edges = [A,B,C,D,X]
base = fix(edges)
for eps in product((-1,1), repeat=len(edges)+1):
    changed = [signed(q,eps[i]*eps[i+1]) for i,q in enumerate(edges)]
    assert fix(changed) == [eps[0]*e*x for x,e in zip(base,eps)]
print("64 projective tree-sign rephasings OK")

# Disk-factor inequality with zeros away from the real line included.
r=F(3,4)
n=0
for y,t,re,im in product(range(-2,3), range(3), range(-10,11),range(-8,9)):
    y,t,re,im=(F(x,16) for x in (y,t,re,im))
    if (re-y)**2 + im**2 > F(1,4):
        continue
    mod2 = (r*r*((t-re)**2+im**2))/((r*r-(re-y)*(t-y))**2+(im*(t-y))**2)
    assert (t-re)**2/4 <= mod2 <= 1
    n+=1
assert (7+F(1,7))/16 < 1 and (4+F(1,4))/16 > F(1,4)
assert 4**81 < 7**80   # theta > 3^(-4)
print(n,"rational disk-factor tests, three-lines constants OK")

# Fourier counting estimate for a finite unit trace block budget.
for N in (4,6,8):
    weights=sorted(1+sum((2*i+1)**2 for i in mode) for mode in product(range(-N//2,N//2),repeat=4))
    cum=0
    for m,value in enumerate(weights,1):
        cum+=value
        assert 64*cum*cum >= m**3
print("AP mesh shells N=4,6,8 OK")
