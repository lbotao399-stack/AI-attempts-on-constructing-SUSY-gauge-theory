"""Local SU(2) color charge sectors and the exact complex staple rotation."""
from collections import Counter
from itertools import combinations
from sympy import Matrix, Rational, I, eye, simplify, symbols

single = Counter()
for k in range(4):
    for subset in combinations([-1,0,1],k):
        single[sum(subset)] += 1
total = Counter()
for a, n in single.items():
    for b, m in single.items():
        total[a+b] += n*m
multiplicity = {spin: total[spin]-total[spin+1] for spin in range(3)}
assert multiplicity == {0:8,1:12,2:4}
assert sum((2*j+1)*count for j,count in multiplicity.items()) == 64
assert sum(v*v for v in range(-2,3))/5 == 2
# Represent the imaginary half-angle by tanh(y/2) = t/2.
# beta' exp(iy T) / beta = I + i t T in both orientations.
t, x, y, z, w = symbols("t x y z w", real=True)
T = Matrix.diag(-I/2,I/2)
U = Matrix([[x+I*y,z+I*w],[-z+I*w,x-I*y]])
for sign in (1,-1):
    M = (eye(2)+sign*I*t*T)*U
    q0, dq = U.trace()/2, (sign*T*U).trace()/2
    assert simplify(M.trace()/2-q0-I*t*dq)==0
assert Rational(6,4)*Rational(3,2)+2 == Rational(17,4)
print("64 Fock weights, local spin multiplicities, both staple orientations and variance contact passed.")
