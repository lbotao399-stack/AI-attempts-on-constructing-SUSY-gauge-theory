"""Exact single-bond, quartic reproduction, and asymptotic-constant checks."""

from math import comb, factorial

import sympy as sp


def skew_edge(block):
    zero = sp.zeros(block.rows)
    return zero.row_join(block).col_join((-block.T).row_join(zero))


# A rotation about the third color axis, followed by a nondiagonal SO(3) lift.
axis = sp.Matrix([0, 0, 1])
cross = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
transverse = sp.eye(3) - axis * axis.T
plus = (transverse - sp.I * cross) / 2
minus = (transverse + sp.I * cross) / 2
assert plus.rank() == minus.rank() == 1
assert plus * minus == sp.zeros(3)
quaternion = sp.Matrix([2, 2, 4]) / 5
q0 = sp.Rational(1, 5)
qx, qy, qz = quaternion
cross_q = sp.Matrix([[0, -qz, qy], [qz, 0, -qx], [-qy, qx, 0]])
left = (2 * q0**2 - 1) * sp.eye(3) + 2 * quaternion * quaternion.T + 2 * q0 * cross_q
assert left.T * left == sp.eye(3) and left.det() == 1
gamma = sp.diag(1, 1, -1, -1)
charge = sp.zeros(2).row_join(sp.eye(2)).col_join((-sp.eye(2)).row_join(sp.zeros(2)))
assert charge.T == -charge and gamma.T * charge == -charge * gamma
Pminus, Pplus = (sp.eye(4) - gamma) / 2, (sp.eye(4) + gamma) / 2
for projector in (plus, minus):
    edge = left * projector
    forward = -sp.kronecker_product(charge * Pminus, edge)
    reverse = -sp.kronecker_product(charge * Pplus, edge.T)
    assert reverse == -forward.T
    assert forward.rank() == 2 and skew_edge(forward).rank() == 4

s = sp.Symbol('s')
kernel = 450 - 4200*s + 12600*s**2 - 15120*s**3 + 6300*s**4
assert [sp.integrate(kernel*s**(j+1), (s, 0, 1)) for j in range(5)] == [1, 0, 0, 0, 0]
bernstein = []
for side in range(2):
    monomials = sp.Poly(kernel.subs(s, (s + side) / 2), s)
    bernstein.append([sum(monomials.nth(j)*sp.Rational(comb(i, j), comb(4, j)) for j in range(i+1)) for i in range(5)])
assert bernstein == [[450, -75, -75, -sp.Rational(45, 2), sp.Rational(15, 4)],
                     [sp.Rational(15, 4), 30, 30, -75, 30]]
assert max(abs(c) for half in bernstein for c in half) == 450
for power in range(-2, 3):
    polynomial = sp.cancel((1 + s**2)**2 * ((1 + sp.I*s)/(1 - sp.I*s))**power)
    assert sp.degree(polynomial, s) == 4

# Rational enclosures use the geometric tail of exp(1) from its 21st term.
e_lower = sum(sp.Rational(1, factorial(j)) for j in range(21))
e_upper = e_lower + sp.Rational(22, 21 * factorial(21))
lower, upper = sp.Rational(545, 10**10), sp.Rational(546, 10**10)
assert 48 * (2304*1350*e_upper*lower)**5 < 1
assert 48 * (2304*1350*e_lower*upper)**5 > 1
pi_lower = sp.Rational(333, 106)
assert 6*16*pi_lower*49*(98*pi_lower)**48 * sp.Rational(9, 8) > 1350*e_upper*10**120

print('Wilson directed/skew ranks 2/4 for both Laurent coefficients')
print('five exact degree-four reconstructions; five reproducing moments; two Bernstein halves')
print('545/10^10 < lim beta D_N < 546/10^10; gain > 10^120')
