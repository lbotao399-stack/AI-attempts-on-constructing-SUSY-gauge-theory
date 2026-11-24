"""Exact resolvent and flat plane tests for the terminal pin."""
from fractions import Fraction
from sympy import Matrix, eye, diag, Rational

# A nonnormal finite-range precision, two disjoint average cells, and
# a diagonal conjugation constant only at the two coarse roots.
D = Matrix([[5,1,0,0],[-2,4,2,0],[0,0,6,1],[1,0,-1,4]])
Q = Matrix([[1,1,0,0],[0,0,1,-1]]) / 2**Rational(1,2)
W = diag(2,3,5,7)
Wc = diag(2,5)
p = Rational(1,4)
G = W*D.inv()*W.inv()
GL = W*(D+p*Q.T*Q).inv()*W.inv()
R = W*Q.T*Wc.inv()
S = Wc*Q*W.inv()
assert Q*Q.T == eye(2)
assert GL-G == -p*G*R*(eye(2)-p*S*GL*R)*S*G

# A periodic nonnormal Wilson hopping channel has the constant right
# and left mode. Tensor translations in four axes have the same mode.
for b in (3,9):
    m = Rational(1,7)
    p = Rational(2,b-1)
    shift = eye(b)[:,list(range(1,b))+[0]]
    D = (m+1)*eye(b)-shift
    P = Matrix.ones(b,b)/b
    assert (D+p*P).inv()-D.inv() == -p/(m*(m+p))*P
    assert P[0,b//2]**4 == Rational(1,b**4)
for m in (Fraction(1,3), Fraction(1), Fraction(1,2592)):
    for j in range(1,15):
        b = 3**j
        p = Fraction(2,b-1)
        scaled = b*p/(m*(m+p))
        assert scaled == 2/(m*(m+(2-m)/b))
        assert 0 < 2/m**2-scaled <= 2*(2-m)/(b*m**3)
print("Conjugated two-sided resolvent, flat Fourier projection and b^-5 coefficient passed.")
