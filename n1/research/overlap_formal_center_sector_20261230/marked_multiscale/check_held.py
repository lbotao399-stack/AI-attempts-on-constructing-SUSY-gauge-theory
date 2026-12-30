"""Exact finite checks of the held-coordinate operation and sixth score."""
import json
from math import factorial
import sympy as s


def held():
    A = s.Matrix([[5, -1, 1], [-1, 4, 1], [1, 1, 6]])
    assert A.is_positive_definite
    C = A.inv()
    E = s.Matrix([[1, 0], [0, 0], [0, 1]])
    marginal = E.T*C*E
    inverse = marginal.inv()
    assert inverse != E.T*A*E
    h = s.Matrix([0, 1, 0])
    assert inverse == E.T*(A - A*h*(h.T*A*h).inv()*h.T*A)*E
    O = s.diag(-1, 1)
    repeated = s.eye(2).col_join(O)
    assert (repeated * marginal * repeated.T).rank() == 2
    assert (O*marginal*O.T).inv() == O*inverse*O.T
    # One independent normalized velocity channel after diagonalization.
    # The derivative is at fixed physical observation x, also when
    # the profile of x has a discontinuity. Mean t, variance 1+2t.
    x, t = s.symbols("x t")
    v = 1+2*t
    logp = -s.log(v)/2 - (x-t)**2/(2*v)
    # Q_j(t,x) = v^(2j) (d^j p)/p
    first = s.cancel(v**2*s.diff(logp, t))
    assert first == s.expand(-v + (x-t)*v + (x-t)**2)
    q = s.Integer(1)
    scores = []
    for j in range(7):
        at_zero = s.Poly(q.subs(t, 0), x)
        scores.append(at_zero.degree())
        assert scores[-1] == 2*j
        if j:
            centered = sum(at_zero.nth(2*l)*s.factorial2(2*l-1) for l in range(j+1))
            assert centered == 0
            # Borel positive half line, exact score integral in units
            # of 1/sqrt(2π), checked by differentiating the Gaussian CDF.
            half = sum(at_zero.nth(2*l+1)*2**l*factorial(l) for l in range(j))
            u = t/s.sqrt(v)
            cdfprime = s.diff(u,t)*s.exp(-u**2/2)
            assert s.diff(cdfprime, t, j-1).subs(t,0) == half
        q = s.expand(v**2*s.diff(q,t) + (first-4*j*v)*q)
    return dict(score_degrees=scores, duplicate_rank=2, cdf_orders=6)


if __name__ == "__main__":
    print(json.dumps(held(), sort_keys=True, separators=(",", ":")))
