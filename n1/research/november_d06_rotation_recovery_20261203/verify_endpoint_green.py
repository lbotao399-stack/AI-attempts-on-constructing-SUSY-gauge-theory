#!/usr/bin/env python3
"""R101 exact finite two-root, cut-scale and angular budget checks (not uniform-limit evidence)."""
from fractions import Fraction as F
import sympy as s


def clean(m):
    return m.applyfunc(s.expand)


def prod(*ms):
    out = ms[0]
    for m in ms[1:]:
        out = clean(out*m)
    return out


def rot(n, a, b, phase=1):
    # Rational unitary 3-4-5 Givens; use complex phases to test * rather than T.
    m = s.eye(n)
    m[a, a] = m[b, b] = s.Rational(3, 5)
    m[a, b] = phase*s.Rational(4, 5)
    m[b, a] = -s.conjugate(phase)*s.Rational(4, 5)
    return m


def exact_words():
    I, eye = s.I, s.eye(6)
    u = prod(rot(6, 0, 3, I), rot(6, 1, 4), rot(6, 2, 5, I),
             rot(6, 1, 2, I), rot(6, 3, 4))
    v = prod(rot(6, 0, 5), rot(6, 1, 3, I), rot(6, 2, 4),
             rot(6, 0, 2, I), rot(6, 3, 5))
    assert prod(u.H, u) == prod(v.H, v) == eye
    lam = tuple(map(s.Rational, ('-2', '-1/4', '1/8', '3/8', '3', '-4')))
    h = prod(u, s.diag(*lam), u.H)
    j = prod(u, s.diag(*(1/l for l in lam)), u.H)
    j0 = prod(v, s.diag(*map(s.Rational, ('1/3', '-8/3', '4', '-6', '2/5', '1/7'))), v.H)
    assert prod(h, j) == prod(j, h) == eye and h.H == h and j.H == j
    assert h != h.T and prod(h, j0) != prod(j0, h)
    roots = [prod(rot(6, 2, 3, I), rot(6, 4, 5)),
             prod(rot(6, 0, 1), rot(6, 4, 5, I)),
             prod(rot(6, 0, 1, I), rot(6, 2, 3))]
    cols = [eye[:, 2*x:2*x+2] for x in range(3)]
    fs = [prod(t.H, j0, e) for t, e in zip(roots, cols)]
    ys = [prod(h, f)-e for f, e in zip(fs, cols)]
    for t, e, f, y in zip(roots, cols, fs, ys):
        assert prod(t, e) == e and prod(t.H, t) == eye
        assert prod(t, y) == prod(prod(t, h, t.H), j0, e)-e
        assert prod(j, e)-f == -prod(j, y)
    checks, companion_mismatches = 0, 0
    for cut in map(s.Rational, ('1/16', '1/4', '1/3', '1', '4', '5')):
        p = prod(u, s.diag(*((1 if abs(x) >= cut else 0) for x in lam)), u.H)
        q = eye-p
        assert prod(h, p) == prod(p, h) and prod(p, p) == p
        assert prod(p, q) == s.zeros(6)
        for w in range(3):
            for z in range(3):
                ew, ez, fw, fz, yw, yz = cols[w], cols[z], fs[w], fs[z], ys[w], ys[z]
                lhs = prod(ew.H, prod(j, ez)-fz)
                assert prod(ew.H, p, j, yz) == prod(fw.H, p, yz)-prod(yw.H, p, j, yz)
                rhs = -prod(ew.H, q, j, yz)-prod(fw.H, yz)+prod(fw.H, q, yz)+prod(yw.H, p, j, yz)
                assert lhs == rhs
                # Reverse block must be taken in this same root z.
                jz = prod(roots[z], j, roots[z].H)
                same = prod(ez.H, jz, ew)
                assert prod(ew.H, jz, ez).H == same
                jw = prod(roots[w], j, roots[w].H)
                if same != prod(ez.H, jw, ew):
                    companion_mismatches += 1
                checks += 1
    assert companion_mismatches > 0
    return checks, companion_mismatches


def exact_exponents():
    low = F(1, 12)
    high = 1-2*F(1, 8)
    x = F(1, 2)/(low+high)
    floor = F(1, 2)+x*low
    assert (x, floor, 1-x*high) == (F(3, 5), F(11, 20), F(11, 20))
    assert F(1, 2) + x*F(3, 4) > floor
    alpha = [F(9, 2), F(3), F(0)]
    assert [t-6 for t in alpha] == [-F(3, 2), -F(3), -F(6)]
    assert [8-t for t in alpha] == [F(7, 2), F(5), F(8)]
    crit = floor/3
    assert 2*floor == F(11, 10) and crit == F(11, 60) and crit>F(1, 6)
    # Arbitrarily slow boundary window allowed: first error retains 9/40.
    assert F(1, 2)-F(3, 2)*crit == F(9, 40)
    # Exact representative dyadic ladders. beta=2^(60k), s=2^(-12j),
    # S=2^(-36k). Grouping 12 bands only changes constants. Explicit
    # finite sums versus geometric estimates (never tests a limiting field).
    for k in range(1, 10):
        lo = F(1, 2**(30*k))*sum(F(1, 2**j) for j in range(3*k+1, 5*k+1))
        hi = F(1, 2**(60*k))*sum(2**(9*j) for j in range(3*k+1))
        bound = F(1, 2**(33*k))
        assert lo <= bound and hi <= F(512, 511)*bound
    # Convolution exponents in four dimensions: both near balls integrate,
    # outer dyadic annuli sum without an endpoint logarithm.
    assert 4-3 > 0 and 4-F(5, 2)>0 and 4-3-F(5, 2)==-F(3, 2)


if __name__ == '__main__':
    checks, bad = exact_words()
    exact_exponents()
    print(f'PASS: {checks} Gaussian-rational rectangular two-endpoint/spectral-cut cases; '
          f'{bad} cases distinguish erroneously mixing root frames in reversal.')
    print('PASS: rational high/low balance, normalized clock and angular powers, '
          'new threshold, and 9 finite dyadic ladders.')
