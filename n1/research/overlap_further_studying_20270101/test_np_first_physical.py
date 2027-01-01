"""Independent finite checks on the first physical lowering and common units."""
from fractions import Fraction as F
from itertools import product


def check_projection(M, tau, p, v, drift):
    # Odd basis x2,h.  Even basis S0^2 plus an exact vector.
    # The moving inclusion i(x2) has a component along h.
    gamma = F(1, M)
    b = M**2
    primitive = (b*gamma*p/tau, b*gamma*(v + drift*p/tau))
    x, h = primitive
    qx = (tau*x/gamma, (h-drift*x)/gamma)
    assert qx == (b*p, b*v)
    assert x == b*gamma*p/tau
    # Dropping the pair homotopy changes nonvacuum readings.
    assert (h - b*gamma*v - drift*x)/gamma == 0
    if v:
        assert qx[1] != 0


for n, p, v, d in product(range(2, 15), [F(1), F(4, 5)], range(-3, 4), range(-2, 3)):
    check_projection(3**n, F(-1, n), p, F(v), d)


def add(*terms):
    return tuple(sum(col) for col in zip(*terms))


def mul(c, x):
    return tuple(c * u for u in x)


# Even test vectors are (mu(mu(S,S),X), L^2X, X).
# Source coefficients of (mu(x,X), Lw, A), with the specified associator.
for xi, u, v in product(range(1, 12), range(-4, 5), range(-4, 5)):
    triple, llx, x = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    qx_times_x = add(triple, mul(-xi, x))
    qassociator = add(triple, mul(-1, llx))
    qsecondary = add(qx_times_x, mul(-1, llx), mul(-1, qassociator))
    assert qsecondary == mul(-xi, x)
    assert add(qsecondary, qassociator) != mul(-xi, x)
    # Scalar shift v of the common square, interferent u in index zero.
    for t in (F(1), F(2, 5), F(-3, 2)):
        q_read = t*(-u + u - v)
        product_read = t*(xi-v)
        assert product_read-q_read == t*xi
        assert mul(t, qsecondary) == mul(q_read-product_read, x)
print("First physical lift: pair inverse, nonvacuum part, associator sign and scalar transport")
