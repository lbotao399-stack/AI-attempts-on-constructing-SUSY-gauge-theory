"""Exact finite controls for corrected_ward_nonvanishing_jan01.md.

Issue 305, overlap-adjoint-20261205, E15.2/E16.2. Li Botao, operator.
OpenAI Codex GPT-6, 1 January 2027. Input c0acad9ce14bbab6b79b84128e6fcccfd19fa138.
No numerical test of the analytic estimates or the actual physical coefficient.
"""

from fractions import Fraction as Q
from itertools import product


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in zip(*b, strict=True)) for row in a)


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def inverse(a):
    return tuple(tuple(Q(entry, det(a)) for entry in row) for row in
                 ((a[1][1], -a[0][1]), (-a[1][0], a[0][0])))


def check_source():
    identity = ((1, 0), (0, 1))
    actual, transported, scale = identity, identity, Q(1)
    for j in range(8):
        # Two charged columns in the signed basis. The reference vector
        # itself is not generally a pure microscopic plus insertion.
        b = Q(1, 2**(j+5))
        a = 1 + Q(1, 2**(j+4))
        step = ((a/27, b/27), (b/27, a/27))
        actual = mul(inverse(step), actual)
        transported = mul(transported, step)
        scale *= Q(27, a+b)
        reference = tuple(tuple(scale*t for t in row) for row in transported)
        assert mul(actual, reference) == ((scale, 0), (0, scale))
        assert actual[1][0] != 0
    # Also check left/right ordering in an ambient noncommuting example.
    a, b = ((1, 1), (0, 1)), ((1, 0), (1, 1))
    assert mul(mul(inverse(b), inverse(a)), mul(a, b)) == identity
    assert mul(mul(inverse(a), inverse(b)), mul(a, b)) != identity


def check_sign():
    # A real symmetric positive compression on two paired lines. Pullback
    # H J has independent entries (a,0,b,-b,0,c) in lexicographic order.
    def pf(v):
        a, b, c = v
        return a*c - b*b

    def tau(v):
        return v[0]+v[2]

    pairs = [v for v in product(range(5), range(-3, 4), range(5)) if pf(v) >= 0]
    for f, g in product(pairs, repeat=2):
        fg = tuple(a+b for a, b in zip(f, g, strict=True))
        polarized = pf(fg) - pf(f) - pf(g)
        trace = f[0]*g[0] + 2*f[1]*g[1] + f[2]*g[2]
        assert polarized == tau(f)*tau(g)-trace >= 0
        if pf(f) > 0 and pf(g) > 0:
            assert polarized > 0
    return len(pairs)**2


def check_powers():
    for w in (Q(3), Q(7, 2), Q(11, 2)):
        assert 3+(w+Q(1, 2))+1-Q(7, 2)-w-Q(1, 10) == Q(9, 10)
    assert 6+1-6-Q(1, 10) == Q(9, 10)
    assert 2*4-4*2 == 0 and 2-1-6+4 == -1
    assert -2*Q(-3, 8)-1 == Q(-1, 4)
    assert 4*Q(-3, 8)+1 == Q(-1, 2)
    assert Q(3, 200)+Q(2, 100) == Q(7, 200) < Q(1, 10)
    for s in range(1, 18):
        assert sum(3**i for i in range(s+1)) < Q(3, 2)*3**s


def check_obstruction():
    # The projection errors and q need to be controlled together.
    # This mean vanishes on the common kernel but is not invariant.
    def mean(v):
        _, b, c, d = v
        return b+2*c+3*d

    def tests(v):
        _, b, c, d = v
        return b+d, -2*c, -2*d

    for v in product(range(-4, 5), repeat=4):
        qv, first, second = tests(v)
        assert mean(v) == qv-first-second
        assert abs(mean(v)) <= abs(qv)+abs(first)+abs(second)
    for missing, v in enumerate(((0, 1, 0, 0), (0, 0, 1, 0), (0, -1, 0, 1))):
        assert mean(v) != 0
        assert all(t == 0 for j, t in enumerate(tests(v)) if j != missing)
    for n in range(1, 13):
        v = (10**(2*n), Q(1, 10**n), 0, 0)
        assert mean(v) == Q(1, 10**n)
        # An uncentered identity in the kernel would invalidate (9).
        assert v[0]+mean(v) > sum(map(abs, tests(v)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_source()
    count = check_sign()
    check_powers()
    check_obstruction()
    print("PASS corrected source order, polarization on", count,
          "pairs, shell powers and finite obstruction controls")
