"""Exact complementary-minor pin expansion, including a vanishing fine body."""
from itertools import combinations
from sympy import Rational, eye, zeros

def pfaffian(a):
    if a.rows == 0:
        return 1
    ans = 0
    for j in range(1, a.rows):
        labels = [k for k in range(1, a.rows) if k != j]
        ans += (-1)**(j+1)*a[0,j]*pfaffian(a.extract(labels, labels))
    return ans

for diag in ([0,0,1,1,2,2], [1,1,2,2,3,3]):
    A = zeros(6)
    for i in range(0,6,2):
        A[i,i+1], A[i+1,i] = diag[i], -diag[i]
    T = eye(6)
    T[0,2], T[3,5] = 2, -1
    A = T.T*A*T
    # The pin uses two independent terminal pairs in the six fine coordinates.
    B = zeros(6)
    B[0,1],B[1,0],B[2,3],B[3,2] = 1,-1,1,-1
    for degree in (0,2,4,6):
        for keep in combinations(range(6),degree):
            block = A.extract(keep, keep)
            pin = B.extract(keep, keep)
            vals = [pfaffian(block+s*pin) for s in (0,1,2,3)]
            assert vals[3]-3*vals[2]+3*vals[1]-vals[0] == 0
            p = Rational(2,7)
            # Exact multilinearity in the two normalized skew generators.
            B1, B2 = zeros(6), zeros(6)
            B1[0,1],B1[1,0] = 1,-1
            B2[2,3],B2[3,2] = 1,-1
            U = B1.extract(keep,keep)
            V = B2.extract(keep,keep)
            c0 = pfaffian(block)
            c1 = pfaffian(block+U)+pfaffian(block+V)-2*c0
            c2 = pfaffian(block+U+V)-c0-c1
            assert pfaffian(block+p*pin) == c0+p*c1+p*p*c2
print("All 64 complementary even minors passed the terminal-pair expansion, including singular bodies.")
