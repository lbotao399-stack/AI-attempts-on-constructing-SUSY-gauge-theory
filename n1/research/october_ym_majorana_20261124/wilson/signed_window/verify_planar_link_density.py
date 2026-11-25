"""Check the planar Gaussian evaluation constants exactly."""
from math import factorial
import sympy as sp

x, y, s = sp.symbols("x y s", real=True)
for degree, expected in (
    (2, 2 + 2*s**2),
    (4, 3 + 6*s**2 - 8*s**3/3 + 2*s**4/3),
):
    diagonal = sum(
        sp.hermite(i,x)**2 * sp.hermite(j,y)**2
        / (2**(i+j)*factorial(i)*factorial(j))
        for i in range(degree+1) for j in range(degree+1-i)
    )
    assert sp.expand(diagonal-expected.subs(s,x**2+y**2)) == 0

quartic = 3+6*s**2-8*s**3/3+2*s**4/3
series = sum(s**j/factorial(j) for j in range(7))
difference = sp.Poly(sp.expand(240*(3*series-quartic)/s),s)
assert difference.all_coeffs() == [1,6,-130,760,-1080,720]
chain = difference.sturm()
assert [sp.sign(q.eval(0)) for q in chain] == [1,-1,-1,-1,1,1]
assert [sp.sign(q.LC()) for q in chain] == [1,1,1,-1,-1,1]
assert difference.count_roots(0,sp.oo) == 0
print("Both Hermite diagonals and the positive half-line quartic-kernel bound verified.")
