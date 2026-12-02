"""Exact transfer-cut, color, Wick-rank and two-arc identities."""

from fractions import Fraction
from itertools import permutations

import sympy as sp


def transfer_cuts():
    # Rational positive square roots with a noncommuting spatial multiplier.
    # The projection has rank two; a second, nonsymmetric mark tests ordering.
    f = sp.Matrix([[3, 1, 1], [1, 4, -1], [1, -1, 3]])
    k = sp.diag(2, 2, 1)
    q = sp.diag(1, 0, 1)
    other = sp.Matrix([[2, 3, 0], [1, -1, 0], [0, 0, 1]])
    y = f * k
    x, t = y.T * y, y * y.T
    assert f.is_positive_definite and x * t != t * x
    for period in (3, 4, 9):
        assert (t**period).trace() == (x**period).trace()
        for left, right in ((q, q), (q, other), (other, q)):
            for lag in range(period):
                kinetic = (x**(period-lag) * left * x**lag * right).trace()
                spatial = (t**(period-lag) * f * left * f.inv()
                           * t**lag * f * right * f.inv()).trace()
                assert kinetic == spatial
            one = (x**(period-1) * left * x * right).trace()
            assert one == (t**period * f.inv() * left * f**2
                           * right * f.inv()).trace()


def car():
    rows = []
    for mode in range(6):
        entries = {}
        for ket in range(64):
            bit = 1 << mode
            if ket & bit:
                entries[ket ^ bit, ket] = (-1)**((ket & (bit-1)).bit_count())
        rows.append(sp.SparseMatrix(64, 64, entries))
    return rows


def charge_projection(rows):
    zero = sp.SparseMatrix.zeros(64)
    charges = [zero.copy() for _ in range(3)]  # Physical Hermitian charge / i.
    monomials = [{}, {}]
    for i, j, k in permutations(range(3)):
        sign = (-1)**sum(a > b for a, b in ((i, j), (j, k), (i, k)))
        for spin in range(2):
            charges[i] -= sign * rows[3*spin+j].T * rows[3*spin+k]
            for external in range(2):
                creation = 3*spin+j
                first, second = 3*external+i, 3*spin+k
                key = (creation, min(first, second), max(first, second))
                # Move the creation to the left and then sort annihilation rows.
                coefficient = sign if first < second else -sign
                monomials[external][key] = monomials[external].get(key, 0) + coefficient
    for tensor in monomials:
        assert sum(value**2 for value in tensor.values()) == 18
    casimir = -sum((charge**2 for charge in charges), zero)
    unit = sp.SparseMatrix.eye(64)
    assert casimir * (casimir-2*unit) * (casimir-6*unit) == zero
    q = (8*casimir-casimir**2)/12
    assert q.T == q == q**2
    return q, casimir


def sector_priors(q, casimir):
    n = sp.Symbol("n")
    u = n*(1-n)
    unit = sp.SparseMatrix.eye(64)
    p2 = casimir*(casimir-2*unit)/24
    weights = [(unit-q, (1-3*u)**2+u**2), (q-p2, 6*u-15*u**2),
               (p2, 5*u**2), (casimir, 12*u)]
    for observable, expected in weights:
        actual = sum(observable[k, k] * n**k.bit_count()
                     * (1-n)**(6-k.bit_count()) for k in range(64))
        assert sp.expand(actual-expected) == 0


def wick_weights(q, rows):
    # The even-algebra contraction generator on canonical Wick degree 2r is -r.
    # L_n = L_0 + n (L_1-L_0).  Keep matrices exact and sparse.
    unit = sp.SparseMatrix.eye(64)
    zero = sp.SparseMatrix.zeros(64)
    number = sum((a.T*a for a in rows), zero)

    def endpoints(operator):
        empty = sum((a.T*operator*a for a in rows), zero)
        full = sum((a*operator*a.T for a in rows), zero)
        anti = (number*operator + operator*number)/2
        return empty-anti, full+anti-6*operator

    # Degree in n of the k-th trace moment is at most 6+k <= 10.
    # Eleven distinct rational points certify the resulting polynomial identity.
    matrices = [q]
    polynomials = []
    for order in range(5):
        diagonals = [(q*matrix).diagonal() for matrix in matrices]
        polynomials.append(diagonals)
        if order == 4:
            break
        updated = [zero.copy() for _ in range(order+2)]
        for power, matrix in enumerate(matrices):
            low, high = endpoints(matrix)
            updated[power] += low
            updated[power+1] += high-low
        matrices = updated

    for node in range(1, 12):
        n = sp.Rational(node, 12)
        h = n*(1-n)
        prior = 6*h-10*h*h
        coeff = (prior**2, sp.Rational(2, 3)*(1-4*h)*(10*h-3)**2,
                 sp.Rational(2, 3)*(380*h**2-200*h+27),
                 sp.Rational(80, 3)*(1-4*h), sp.Integer(20))
        occupations = [n**k.bit_count()*(1-n)**(6-k.bit_count()) for k in range(64)]
        for order, diagonals in enumerate(polynomials):
            actual = sum(n**power*sum(p*v for p, v in zip(occupations, diagonal))
                         for power, diagonal in enumerate(diagonals))
            expected = sum((-r)**order * h**r * coeff[r] for r in range(5))
            assert actual == expected


def thermal_kernel():
    for period in (3, 4, 36, 129):
        for decay in (Fraction(1), Fraction(1, 3), Fraction(11, 13)):
            def kernel(lag):
                return (decay**lag + decay**(period-lag)) / (1+decay**period)
            assert 1-kernel(1) == (1-decay)*(1-decay**(period-1))/(1+decay**period)
            assert 0 <= 1-kernel(1) <= 1-decay
            for lag in range(1, period):
                assert kernel(lag)**2 <= kernel(lag-1)*kernel(lag+1)

    a, w1, w2, w3 = sp.symbols("a w1 w2 w3", nonzero=True)
    w = w1+w2+w3
    d = 2*w-w1**2-w2**2-w3**2
    assert sp.expand((a+w)**2+1+d-(a+1/a)*(a+w)
                     - (a+2-1/a)*w-w**2+w1**2+w2**2+w3**2) == 0


if __name__ == "__main__":
    transfer_cuts()
    rows = car()
    q, casimir = charge_projection(rows)
    sector_priors(q, casimir)
    wick_weights(q, rows)
    thermal_kernel()
    print("PASS: ordered transfer cuts, six-mode charge sectors, two cubic "
          "spinor coefficients, all five Wick weights, thermal kernels and dispersion")
