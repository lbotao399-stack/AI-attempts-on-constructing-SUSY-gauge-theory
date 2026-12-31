"""Exact matrix and closed-walk checks for the massless susceptibility."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

import sympy as sp


def matrix_test():
    # A noncommuting rational polar decomposition. No lattice lift is needed.
    I = sp.eye(4)
    grading = sp.diag(1, 1, -1, -1)
    O = sp.kronecker_product(sp.Matrix([[4, -3], [3, 4]])/5, sp.eye(2))
    P = O * sp.diag(sp.Matrix([[3, 1], [1, 2]]), sp.diag(4, 2)) * O.T
    V = grading * O * grading * O.T
    W = V*P
    B, X = (W+W.H)/2, (W-W.H)/2
    assert V.H*V == I and P.is_positive_definite and W.H*W == P**2
    assert W.H == grading*W*grading and P*X != X*P
    S = ((I+V)/2).inv()-I
    assert S.H == -S and S*(W+P) == P-W
    C = 3*I-B
    p = 18*I + 14*C + 9*C**2 + 2*C**3
    L = (X*p + p*X)/2
    comm = X*L-L*X
    assert L.H == -L and not comm.is_zero_matrix
    A = L*P
    F = L*B + comm/2

    def scalar(Y, Z):
        return sp.re((Y.H*Z).trace())

    assert scalar(A+F, S) == -scalar(L, X) == -scalar(X, X*p)
    assert scalar(A, A) == ((L.H*L)*(B**2-X**2)).trace()
    assert scalar(F, F) == scalar(L*B, L*B) + scalar(comm, comm)/4
    for t in (-2, 1, 800):
        cost = 4*scalar(L*B, L*B) + 2*scalar(L*X, L*X) + scalar(comm, comm)/2
        assert (t**2*scalar(S, S)-2*t*scalar(L, X)+cost
                == scalar(t*S+A+F, t*S+A+F) + scalar(A-F, A-F))


def ordered_partitions(n):
    # Positive and negative steps on each axis have equal counts.
    for i, j, k in product(range(n+1), repeat=3):
        if i+j+k <= n:
            yield i, j, k, n-i-j-k


def walk_cost(length, marks):
    """Weight each returning word of nonzero spin trace by the squared swap bound."""
    value = Q(0)
    for a in ordered_partitions(length//2):
        area = sum(a[i]*a[j] for i in range(4) for j in range(i))
        paths = factorial(length) // prod(factorial(i)**2 for i in a)
        marked = sum(prod(comb(2*i, 2*j) for i, j in zip(a, u))
                     for u in ordered_partitions(marks//2))
        value += Q(paths*marked*area**2, 2**length*comb(length, marks))
    return value


def spin_average(poly, variables):
    # Independent uniform angles. Only even cosine powers survive.
    return sum(c*prod(Q(comb(j, j//2), 2**j) if j % 2 == 0 else 0 for j in powers)
               for powers, c in sp.Poly(poly, *variables).terms())


def costs():
    x = sp.Symbol("x")
    p = 18+14*x+9*x**2+2*x**3
    angles = sp.symbols("z:4")
    kinetic = 4-sum(z*z for z in angles)
    B = 3-x
    free = lambda f: spin_average(f.subs(x, sum(angles)), angles)
    linear = free(kinetic*p)
    square = free(kinetic*(4*B**2+2*kinetic)*p**2)
    assert linear == Q(135, 2) and square == Q(858867, 16)
    assert 12*linear**2 > square
    print(f"Free linear and quadratic terms {linear}, {square}")

    lengths = range(2, 11, 2)
    two = [walk_cost(n, 2) for n in lengths]
    four = [0]+[walk_cost(n, 4) for n in range(4, 11, 2)]
    assert two == [0, 3, 144, 4860, Q(268275, 2)]
    assert four == [0, 9, 144, 3564, Q(178335, 2)]

    def loss(poly, table):
        return sum(poly.expand().coeff(x, n)*w for n, w in zip(lengths, table))/(3*125**2)

    # Absolute coefficients are taken before different ordered products are added.
    # The commutator is (X²p - pX²)/2. It contributes a further 1/2.
    lo = linear-loss(x**2*p, two)
    hi = square+loss(4*x**2*(3+x)**2*p**2, two)+loss(Q(5, 2)*x**4*p**2, four)
    assert lo == Q(2109357, 31250) and hi == Q(13495748891, 250000)
    assert lo > Q(6749, 100) and hi < 54000
    assert 12*(1600*lo-hi)/800**2 > Q(5061, 5000) > 1
    assert 12*(1600*Q(6749, 100)-54000)/800**2 == Q(5061, 5000)
    print(f"Bounds after the holonomy errors {lo}, {hi}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    matrix_test()
    costs()
