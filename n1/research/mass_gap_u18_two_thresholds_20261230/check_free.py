"""Exact free-jet checks. Python 3.9+, no third-party packages.

Check the symbols in free-jets.md by polynomial identities over Z[i].
The colour determinant refers to LatticeGap.Checks.Color.rotR. The
character computation uses the letters of RingSplit.FreeModel.Low.
This is a separate arithmetic check, not an axiom of the Lean proof.
"""

from collections import defaultdict
from itertools import combinations, product
from math import comb, prod


def check(ok):
    if not ok:
        raise ValueError("free-jet identity failed")


class Poly:
    """Sparse polynomials in eight commuting variables, with i^2 = -1."""

    def __init__(self, value):
        if isinstance(value, int):
            value = {(0, ()): value}
        self.data = {k: v for k, v in value.items() if v}

    def __eq__(self, other):
        return self.data == poly(other).data

    def __add__(self, other):
        out = defaultdict(int, self.data)
        for k, v in poly(other).data.items():
            out[k] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.data.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = defaultdict(int)
        for (i, x), c in self.data.items():
            for (j, y), d in poly(other).data.items():
                out[((i + j) % 2, tuple(sorted(x + y)))] += c * d * (-1 if i == j == 1 else 1)
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0)
        return prod([self] * n, start=Poly(1))


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


I = Poly({(1, ()): 1})
variables = tuple(Poly({(0, (i,)): 1}) for i in range(8))
u, v, w, z = (variables[j:j+2] for j in range(0, 8, 2))
four = range(4)
two = range(2)


def block(x):
    a, b, c, d = x
    return ((d-I*c, -I*a-b), (-I*a+b, d+I*c))


def twice(x, y):
    """2 times the covector whose Weyl block is the outer product."""
    a, b, c, d = (r*s for r in x for s in y)
    return I*(b+c), c-b, I*(a-d), a+d


def det(x, y):
    return x[0]*y[1] - x[1]*y[0]


def check_symbols():
    check(I**2 == -1)
    p = twice(u, v)
    a = block(p)
    check(all(a[j][k] == 2*u[j]*v[k] for j, k in product(two, repeat=2)))
    check(sum(r**2 for r in p) == 0)
    t, q = a
    adj = ((q[1], -t[1]), (-q[0], t[0]))
    for m in two:
        check(adj[m][0]*u[0] + adj[m][1]*u[1] == 0)
        check(a[m][0]*v[1] - a[m][1]*v[0] == 0)
    # Literal upper and lower blocks at arbitrary momentum.
    x = variables[:4]
    r, s = block(x)
    check(det(r, s) == sum(t*t for t in x))
    check((s[1], -r[1], -s[0], r[0]) ==
          (x[3]+I*x[2], I*x[0]+x[1], I*x[0]-x[1], x[3]-I*x[2]))
    print("PASS  U01 Weyl blocks, null momentum and both Dirac polarizations")

    lin = [block(tuple(int(j == m) for j in four)) for m in four]
    for left, h in [(True, twice(u, w)), (False, twice(z, v))]:
        check(sum(p[m]*h[m] for m in four) == 0)
        f = [[p[m]*h[n] - p[n]*h[m] for n in four] for m in four]
        for n in four:
            check(sum(p[m]*f[m][n] for m in four) == 0)
        for i, j, k in combinations(four, 3):
            check(p[i]*f[j][k]+p[j]*f[k][i]+p[k]*f[i][j] == 0)
        for i, a, j, b in product(two, repeat=4):
            t = sum(lin[m][i][a]*lin[n][j][b]*f[m][n] for m, n in product(four, repeat=2))
            want = u[i]*u[j]*(b-a)*det(v, w) if left else v[a]*v[b]*(j-i)*det(u, z)
            check(t == 4*want)
    print("PASS  Maxwell, Bianchi and both curvature symbols in all 16 components")


def check_colour():
    p, q, r, s = variables[:4]
    rows = [
        [p*p+s*s-r*r-q*q, 2*s*r+2*p*q, 2*s*q-2*p*r],
        [2*s*r-2*p*q, p*p+r*r-s*s-q*q, 2*r*q+2*p*s],
        [2*s*q+2*p*r, 2*r*q-2*p*s, p*p+q*q-s*s-r*r],
    ]
    a, b, c = rows
    value = sum(a[j]*(b[(j+1)%3]*c[(j+2)%3] - b[(j+2)%3]*c[(j+1)%3]) for j in range(3))
    n = p*p+q*q+r*r+s*s
    check(value == n**3)
    for i, j in product(range(3), repeat=2):
        check(sum(rows[i][k]*rows[j][k] for k in range(3)) == int(i == j)*n**2)
    print("PASS  adjoint colour determinant and all 9 orthogonality identities")


def count(up_to):
    """SO(3) invariants. Twice the engineering weight, integer spin weights."""
    character = {(0, 0): 1}
    for weight in range(3, up_to+1):
        r = (weight-3)//2
        odd = weight % 2
        multiplicity = 2*(r+1)*(r+3-odd)
        # Count independent Cauchy data on the three-dimensional hyperplane.
        basis = 4*comb(r+2, 2) if odd else 2*(3*comb(r+2, 2)-comb(r+1, 2))
        check(multiplicity == basis)
        for spin in (-1, 0, 1):
            out = defaultdict(int)
            for (d, k), a in character.items():
                for j in range((up_to-d)//weight+1):
                    b = comb(multiplicity, j) if odd else comb(multiplicity+j-1, j)
                    out[d+j*weight, k+j*spin] += a*b
            character = out
    dims = [character[d, 0]-character[d, 1] for d in range(1, up_to+1)]
    check(dims[:12] == [0]*5+[6, 24, 69, 156, 318, 636, 1253])
    check(all(n >= 0 for n in dims))
    print("PASS  exact-weight colour singlets through weight 12", dims[:12])
    print("      cumulative counts", [sum(dims[:d]) for d in (6, 7, 8, 9, 10, 11, 12)])
    print("      through weight", up_to, "cumulative", sum(dims))


if __name__ == "__main__":
    check_symbols()
    check_colour()
    count(32)
