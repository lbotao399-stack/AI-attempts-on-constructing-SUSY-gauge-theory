"""Independent algebraic checks of the three scaled positive-block estimates."""
from fractions import Fraction as F
import sympy as S

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Exact anticommuting Wilson spin matrices, in original grading order.
eye = S.eye(2)
pauli = [S.Matrix([[0,1],[1,0]]), S.Matrix([[0,-S.I],[S.I,0]]), S.diag(1,-1)]
g = [S.kronecker_product(pauli[1],s) for s in pauli] + [S.kronecker_product(pauli[0],eye)]
grading = g[0]*g[1]*g[2]*g[3]
assert grading == S.diag(1,1,-1,-1)
P = lambda i,j: (S.eye(4)+S.I*g[i]*g[j])/2
r = P(0,1)+P(2,3)
t = r+P(0,2)+P(3,0)
k = r+P(0,2)+P(0,3)+P(1,2)+P(1,3)
assert r[:2,:2] == eye
assert (t[:2,:2]-2*eye)**2 == eye/2 and S.Rational(71,100)**2 > S.Rational(1,2)
assert sorted(k[:2,:2].eigenvals()) == [2,4]
assert min(k[2:,2:].eigenvals()) < 2
assert (r+P(0,2)+P(0,3)) != t
print("Positive spin weights 1, at least 129/100, and 2. Reversed grading and 03 controls rejected")

# X_i are freely noncommuting skew-adjoint symbols.
A,B,C,D = S.symbols("A B C D",commutative=False)
def dagger(x):
    return x.adjoint().xreplace({S.adjoint(a):-a for a in (A,B,C,D)})
def gram(x):
    return dagger(x)*x
def cost(x,y):
    return S.I*(x*y-y*x)
c = S.Rational(7,5)
base = 2*sum(map(gram,(A,B,C,D)))-c*(cost(A,B)+cost(A,D)+cost(B,C)+cost(C,D))
square1 = gram(c*A+S.I*(B+D))
square2 = gram(c*C+S.I*(D-B))
extra = (gram(A)+gram(C))/25
assert S.expand(base-square1-square2-extra) == 0
assert S.expand(base-square1-gram(c*C+S.I*(D+B))-extra) != 0
assert S.expand(base-square1-square2) != 0
assert F(5572,1000) > F(137,100)*F(4056,1000)
print("Four commutators and positive Gram identity passed. Wrong sign and missing term rejected")

u = F(16,1000)
assert 1-6*F(51,50)*u >= F(9,10)
assert (F(97,120)-F(1,4)*F(1,30)) == F(4,5)
assert (F(4,5)-F(1,2)-F(1,8))/(1+F(1,2)) == F(7,60)
assert F(199,100)*F(1,2) >= F(202,100)*F(49,100)

def check(name,a,b,m,floor,spin,slope,costL,threshold):
    assert 1-a*u > 0 and F(49,100)*m <= 2*a
    assert a*a*u+b <= 2*a
    assert (2-costL*u)>0
    lower = ((2-costL*u)*floor + slope*spin - 2*a)/64
    assert lower>threshold
    print(name,"positive-block ratio at least",lower,">",threshold)
    return lower
check("path",F(156,100),F(306,100),4,F(98,100),1,F(1764,1000),F(1764,100),F(1,200))
check("triangle",F(208,100),F(408,100),8,F(98,100),F(129,100),F(196,100),F(588,100),F(1,400))
check("complete",F(314,100),F(612,100),12,F(137,100),2,F(196,100),F(588,100),F(1,400))
assert (2-F(588,100)*u)*F(98,100)+F(196,100)*2-2*F(314,100) < 0
assert (2-F(5292,100)*u)*F(98,100)+F(1764,1000)*F(129,100)-2*F(208,100)<0
print("Weak two-plane complete estimate and unaveraged triangle estimate fail at the cutoff")
