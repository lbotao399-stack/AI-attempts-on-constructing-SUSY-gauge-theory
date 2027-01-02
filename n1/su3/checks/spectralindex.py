"""A09. Exact checks of the full U(3) heat coefficient and octet subtraction."""
from itertools import combinations, product
from sympy import I, Matrix, eye, kronecker_product as kron, LeviCivita, zeros

s = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]),
     Matrix.diag(1, -1)]
gamma = [kron(s[1], v) for v in s] + [kron(s[0], eye(2))]
grading = gamma[0]*gamma[1]*gamma[2]*gamma[3]
assert grading == Matrix.diag(1, 1, -1, -1)
planes = list(combinations(range(4), 2))
biv = [gamma[i]*gamma[j] for i, j in planes]
for g in biv:
    assert (grading*g).trace() == 0
for (i, j), (k, l) in product(enumerate(planes), repeat=2):
    assert (grading*biv[i]*biv[k]).trace() == 4*LeviCivita(*j, *l)


def unit(i, j):
    x = zeros(3)
    x[i, j] = 1
    return x


skew = [I*unit(i, i) for i in range(3)]
for a, b in combinations(range(3), 2):
    skew.extend([unit(a, b)-unit(b, a), I*(unit(a, b)+unit(b, a))])
assert all(x.H == -x for x in skew)
assert Matrix.hstack(*(x.reshape(9, 1) for x in skew)).rank() == 9
# Restrict [F, .] to the traceless subspace without any orthonormal-basis convention.
octet = [unit(i, j) for i, j in product(range(3), repeat=2) if i != j]
octet.extend([unit(0, 0)-unit(2, 2), unit(1, 1)-unit(2, 2)])
basis = Matrix.hstack(*(x.reshape(9, 1) for x in octet))
inverse = basis.pinv()


def action(x):
    columns = Matrix.hstack(*((x*y-y*x).reshape(9, 1) for y in octet))
    mapped = inverse*columns
    assert basis*mapped == columns
    return mapped


ad = [action(x) for x in skew]
assert sum(ad[:3], zeros(8)) == zeros(8)
for i, j in product(range(9), repeat=2):
    x, y = skew[i], skew[j]
    assert (ad[i]*ad[j]).trace() == 6*(x*y).trace() - 2*x.trace()*y.trace()
    assert action(x*y-y*x) == ad[i]*ad[j]-ad[j]*ad[i]


def integral(curvature):
    # Coefficient of dx1 dx2 dx3 dx4 in tr(F wedge F).
    z = sum(LeviCivita(*u, *v)*(x*y).trace()
            for u, x in zip(planes, curvature) for v, y in zip(planes, curvature))
    size = curvature[0].rows
    B = sum((kron(a, b) for a, b in zip(biv, curvature)), zeros(4*size))
    assert (kron(grading, eye(size))*B*B).trace() == 4*z
    return z


F = [skew[3]+skew[0], skew[6], skew[5], skew[7], skew[4], skew[3]+skew[2]]
assert F[0]*F[1] != F[1]*F[0]
assert integral(list(map(action, F))) == 6*integral(F) - 2*integral([Matrix([[x.trace()]]) for x in F])
assert integral(list(map(action, F))) != 0
# Diagonal U(3) lift with arbitrary periods in each of the three lines.
def q(p):
    a, b, c, d, e, f = p
    return a*f - b*e + c*d


for periods in product(range(-1, 2), repeat=6):
    other = (0, 1, 1, 1, -1, 2)
    rows = [other, tuple(reversed(other)),
            tuple(v-o-r for v, o, r in zip(periods, other, reversed(other)))]
    lines = -sum(q(tuple(a-b for a, b in zip(x, y))) for x, y in product(rows, repeat=2))
    assert lines == -6*sum(q(x) for x in rows)+2*q(periods)
    assert (lines-2*q(periods)) % 6 == 0
print("36 Clifford traces, 81 U(3) pairs, noncommuting two-form and 729 split lifts passed")
