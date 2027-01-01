"""Finite checks for corrected_ward_{descent,soft_curl}_jan01.md.

Issue 305, E15.2/E16.2, overlap-adjoint-20261205.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input main c0acad9ce14bbab6b79b84128e6fcccfd19fa138.
These calculations check signs, finite ranks and powers, not analytic bounds.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from sympy import I, Matrix, Poly, Symbol, diag, expand


def graded_motion():
    # Canonically order the two sites. da is the displacement derivative
    # of a_mu, pa that of a_d in the common direction. q b = da - pa.
    out = Counter()
    expected = Counter()
    for site in (0, 1):
        def add(x, y, coeff):
            ordered = (x, y) if site == 0 else (y, x)
            out[site, *ordered] += coeff

        # Derivative of V plus q applied to b_{d,mu} phi.
        for a, b, c in [('pa', 'phi', 1), ('ad', 'pphi', 1),
                        ('da', 'phi', 1), ('pa', 'phi', -1)]:
            add(a, b, c)
        # Both a's are odd. The reverse-site term starts in reverse order.
        for which in (0, 1):
            sign = -1 if which else 1
            add('dphi' if which == 0 else 'ad', 'amu' if which == 0 else 'pphi', sign)
        for a, b in [('da', 'phi'), ('dphi', 'amu')]:
            expected[site, *((a, b) if site == 0 else (b, a))] += 1
    assert out == expected
    assert Q(3, 2) * Q(2, 3) == 1 and Q(9, 2)*Q(2, 3)/3 == 1
    print("PASS: graded displacement on both sites and curl coefficient")


def circles(k):
    """Each w is traceless Hermitian. Scale factors do not affect its circle."""
    t = Symbol("t")
    z = Matrix([1, t])
    used = []
    for b in range(1, 10):
        a = b+I*b*b
        rotation = Matrix([[1, -a.conjugate()], [a, 1]])
        w = rotation * diag(1, -1) * rotation.H
        assert w.applyfunc(expand) == Matrix([[1-b*b-b**4, 2*a.conjugate()],
                                              [2*a, b*b+b**4-1]])
        divisor = Matrix.hstack(k*z, w*z).det()
        coeffs = Matrix([expand(divisor).coeff(t, i) for i in range(3)])
        if coeffs.is_zero_matrix or any(Matrix.hstack(coeffs, a).rank() == 1 for a in used):
            continue
        samples = []
        for phase in (1, I, -1, -I, (3+4*I)/5, (3-4*I)/5):
            v = rotation*Matrix([1, phase])
            u = v.conjugate().T
            assert expand((u*w*v)[0]) == 0
            component = expand((u*k*v)[0])
            if component != 0:
                samples.append((v, u, component))
            if len(samples) == 4:
                break
        assert len(samples) == 4
        used.append(coeffs)
        yield samples
        if len(used) == 4:
            return


def recover(k):
    # Unknowns are the two quadratic components and four independent
    # *linear* spinors. A different free value per sample is a bad control.
    rows = []
    for j, samples in enumerate(circles(k)):
        for v, u, component in samples:
            a, b = v
            row = [expand(x*y) for x in u for y in (a*a, a*b, b*b)] + [0]*8
            row[6+2*j:8+2*j] = [expand(-component*x) for x in v]
            rows.append(row)
    m = Matrix(rows)
    assert m.shape == (16, 14)
    t = Symbol("t")
    z = Matrix([1, t])
    deriv = k*z
    terms = [Poly(expand(f*t**i), t) for f in (-deriv[1], deriv[0]) for i in range(3)]
    curl = Matrix([[f.nth(j) for f in terms] + [0]*8 for j in range(4)])
    # Exact rank over Gaussian rationals via realification.
    def rank(a):
        r, s = a.as_real_imag()
        real = r.row_join(-s).col_join(s.row_join(r))
        value = real.to_DM().rank()
        assert value % 2 == 0
        return value // 2

    assert rank(m) == rank(m.col_join(curl)) == 12
    bad = m[:, :6].row_join(diag(*([1]*16)))
    assert rank(bad.col_join(curl[:, :6].row_join(Matrix.zeros(4, 16)))) > rank(bad)
    return int(k.det() == 0)


def test_circles():
    for b, c, d in combinations(range(1, 10), 3):
        axes = Matrix([(2*t, 2*t*t, 1-t*t-t**4) for t in (b, c, d)])
        assert axes.det() == 4*(c-b)*(d-b)*(d-c)*(1-b*c*d*(b+c+d)) != 0
    print("PASS: all 84 spatial triples in the fixed nine-circle construction")
    examples = [Matrix.eye(2), diag(1, -1), diag(2, 0), diag(0, 1),
                Matrix([[0, 1], [1, 0]]), Matrix([[0, I], [-I, 0]]),
                Matrix([[1, 1+I], [1-I, 2]]), Matrix([[1, 3-I], [3+I, -2]])]
    assert sum(map(recover, examples)) == 3
    print("PASS: 8 real transfer examples including 3 null, rank 12, bad gradient detected")


def cutoff_controls():
    # Commuting positive products can fail to commute after compression.
    x, y = Matrix([1, 1, 1]), Matrix([1, 0, -1])
    a, b, p = x*x.T, y*y.T, diag(1, 1, 0)
    assert a*b == b*a
    assert p*a*p*b*p != p*b*p*a*p

    # Verify the iterated commutator placement in (9) on matrix units.
    for m, j, k in product(range(1, 10), range(9), range(9)):
        assert (1+j)**m-(1+k)**m == sum(
            comb(m, l)*(j-k)**l*(1+k)**(m-l) for l in range(1, m+1))
    # At t = eta / 2^(2j) the sum of errors grows with the number
    # of shells for fixed K. At fixed last shell it vanishes with K.
    for n in range(1, 16):
        absolute = sum(Q(1, 2**j) for j in range(n+1))
        loss = sum(4**j for j in range(n+1))
        assert absolute < 2 and loss == (4**(n+1)-1)//3
        assert loss > 4**n and Q(loss, 16**n) <= Q(2, 4**n)
    assert Q(1, 2)+Q(9, 2)-Q(3, 2) == Q(7, 2)
    print("PASS: nonlocal compression, 729 time commutators, ordered cutoff losses")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    graded_motion()
    test_circles()
    cutoff_controls()
