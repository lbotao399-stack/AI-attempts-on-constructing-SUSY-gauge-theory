"""Exterior-square cycle and independent octet cumulant in collinear time."""
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
from random import Random
from sympy import Matrix, diag

rng = Random(103)
def matrix(n):
    return Matrix(n,n,lambda i,j:rng.randrange(-4,5))


def exterior(A):
    pairs = list(combinations(range(4),2))
    return Matrix([[A.extract(p,q).det() for q in pairs] for p in pairs])


def poly(a,b,c,d):
    t = a*b.adjugate()*c*d.adjugate()
    return t.det()**2*t.trace()**3-t.adjugate().trace()**3


for singular in range(4):
    x,y,z,w = [matrix(6) for _ in range(4)]
    U,V,F,G = [matrix(4) for _ in range(4)]
    if singular&1:
        x[0,:] = x[4,:]
    if singular&2:
        V[0,:] = V[3,:]
    assert poly(-8*x*exterior(U)*y.T,-8*z*exterior(V)*y.T,
                -8*z*exterior(F)*w.T,-8*x*exterior(G)*w.T)==0
b = Fraction(1,16)
assert (4+2*b)**3-b*b*(4+2/b)**3==Fraction(-57375,512)
A = diag(2,2,16,16,16,-16)
B = diag(8,8,16,16,16,-16)
assert poly(A,B,A.T,B.T)!=0

# pi^2 suppressed. Time gamma off-diagonal identity, C=diag(-J,J).
# On the time axis S(t)=gamma_4 C^-1/t^3. 27 clears all cross gaps of odd length.
def line(x,y):
    i,v,a = x
    j,w,b = y
    if v!=w or i%2==j%2 or a==b:
        return 0
    return (2*(i%2)-1)*(1-2*a)*(27//(i-j)**3)


@lru_cache(None)
def pf(rows):
    if not rows:
        return 1
    return sum((-1)**(j+1)*k*pf(rows[1:j]+rows[j+1:])
               for j,r in enumerate(rows[1:],1) if (k:=line(rows[0],r)))


def expect(points):
    s = 0
    for colors in product(range(8),repeat=len(points)):
        s += pf(tuple((i,c,x) for i,c in zip(points,colors) for x in range(2)))
    return Fraction((-1)**sum(i%2==0 for i in points)*s,27**len(points))


raw = expect((0,1,2,3))
dis = sum(expect((0,i))*expect(tuple(j for j in range(1,4) if j!=i)) for i in range(1,4))
print("Octet cumulant in pi^-8 units:",raw,dis,raw-dis)
assert raw==Fraction(47152,729)
assert dis==Fraction(46720,729)
assert raw-dis==Fraction(16,27)
