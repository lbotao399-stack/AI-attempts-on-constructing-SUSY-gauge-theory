"""Finite exact checks of (V2)–(V4). No gauge-field sampling."""
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from sympy import I, Matrix, Rational, diag, expand, eye, symbols


def det(a):
    return expand(a.applyfunc(expand).det(method="domain-ge"))


def tiny(rows):
    if len(rows) == 2:
        (a, b), (c, d) = rows
        return a*d-b*c
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def check_frame(r):
    # Integer-scaled coisometries on two sites, with differing color frames.
    h = 3*eye(3)-2*Matrix.ones(3)
    P = [h.row_join(4*eye(3)), (4*eye(3)).row_join(-h)]
    for p in P:
        assert p*p.T == 25*eye(3)
    # Lift each real entry to a 2x2 scalar block. Normalization cancels.
    A = Matrix([[1, 2, 0], [0, 1, -1], [2, 0, 1],
                [1, 1, 3], [3, -1, 1], [-1, 0, 1]])[:, :r]
    B = [(p.T*A[3*x:3*x+3, :]).tolist() for x, p in enumerate(P)]
    count = 0
    for charts in [((0,),), ((0, 1),), ((0,), (1,))]:
        S = sum(charts, ())
        A0 = A.extract([3*x+c for x in S for c in range(3)], range(r))
        gram = det(A0.T*A0)
        assert gram > 0
        rows = []
        for chart in charts:
            # Each chart has a spin cut sign in a common AP frame.
            for p in range(6):
                for signs in product([-1, 1], repeat=len(S)):
                    rows.append(tuple(sum(signs[x]*(-1)**x*B[x][p][k]
                                          for x in chart) for k in range(r)))
        total = sum(tiny(t)**2 for t in product(rows, repeat=r))
        assert total == factorial(r)*(25*2**len(S))**r*gram
        count += len(rows)**r
    return count


def check_gram(r):
    # A dense quaternionic array in complex representation.
    n = 4
    J = diag(*(Matrix([[0, 1], [-1, 0]]) for _ in range(r)))
    A = Matrix(n, 2*r, lambda i, j: (3*i*i+j*i+j+1) % 7-3
               + I*((i*j*j+2*i+j) % 5-2))
    B = A.conjugate()*J
    E = Matrix.vstack(*(v for i in range(n) for v in (A[i, :], B[i, :])))
    u = symbols('u0:4')
    paired = 0
    for K in combinations(range(n), r):
        m = det(E.extract([2*i+k for i in K for k in range(2)], range(2*r)))
        assert m >= 0
        paired += m*prod(u[i] for i in K)
    ordinary = 0
    nonreal = 0
    for S in combinations(range(2*n), 2*r):
        m = det(E.extract(S, range(2*r)))
        nonreal += int(m != m.conjugate())
        ordinary += expand(m*m.conjugate())*prod(u[i//2] for i in S)
    assert nonreal and expand(ordinary-paired**2) == 0
    for w in [[1]*n, [Rational(1, 1+i*i) for i in range(n)]]:
        W = diag(*(v for a in w for v in (a, a)))
        volume = paired.subs(dict(zip(u, w)))
        assert volume > 0 and det(E.H*W*E) == volume**2
    return nonreal


def check_cover(r):
    # One coordinate. The four-axis bound follows by independent shifts.
    N, length = 32, 24
    masks = [sum(1 << j for j in range(N) if (x-j) % N < length)
             for x in range(N)]
    minimum = N
    for sites in combinations_with_replacement(range(N), r):
        ok = (1 << N)-1
        for x in sites:
            ok &= masks[x]
        minimum = min(minimum, ok.bit_count())
    assert minimum == N-r*(N-length)
    return minimum


for r in (2, 3):
    print("r", r, "sign/plane/chart words", check_frame(r),
          "nonreal minors", check_gram(r), "min axis shifts", check_cover(r))
