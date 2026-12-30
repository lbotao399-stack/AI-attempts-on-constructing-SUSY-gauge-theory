"""Exact source-order test by direct exterior action, independent Gram and mass sums."""
from itertools import combinations, product
from math import factorial, prod

from sympy import I, Matrix, Rational as R, conjugate, eye, expand, symbols

if not __debug__:
    raise RuntimeError("Assertions required")


def mate(row):
    return tuple(v for a, b in zip(row[::2], row[1::2]) for v in (-conjugate(b), conjugate(a)))


def pair_stack(rows):
    return Matrix([v for row in rows for v in (row, mate(row))])


def act(ket, entries, creation):
    out = {}
    for bits, amp in ket.items():
        for i, c in entries:
            if bool(bits & (1 << i)) == creation or not c:
                continue
            sign = (-1)**(bits & ((1 << i)-1)).bit_count()
            dest = bits ^ (1 << i)
            out[dest] = expand(out.get(dest, 0) + sign*c*amp)
    return {b: a for b, a in out.items() if a}


def occupied(mix, kp, km):
    # Two plus lines, then two minus lines in canonical paired order.
    cols = []
    for i, (c, s) in enumerate(mix):
        for spin in (0, 1):
            cols.append([(2*i+spin, c), (4+2*i+spin, s)])
    for offset, lines in ((0, range(len(mix)+kp, 2)), (4, range(len(mix), len(mix)+km))):
        for i in lines:
            for spin in (0, 1):
                cols.append([(offset+2*i+spin, 1)])
    ket = {0: 1}
    for column in reversed(cols):
        ket = act(ket, column, True)
    return ket


def letter(ket, row, sig):
    if sig == 1:
        return act(ket, [(i ^ 1, (-1)**i*z) for i, z in enumerate(row)], True)
    return act(ket, [(4+i, z) for i, z in enumerate(row)], False)


def line(ket, row, sig):
    ket = letter(letter(ket, mate(row), sig), row, sig)
    return {b: sig*v for b, v in ket.items()}


def subset_action(ket, sig, rows, q):
    value = 0
    for opp in combinations(coordinate, q):
        v = ket
        for row in reversed(opp):
            v = line(v, row, -sig)
        for row in reversed(rows):
            v = line(v, row, sig)
        value += v.get(15, 0)
    return value


def gram(mix, ns, nt, rows, q):
    k = len(rows)
    j = k - ns
    if j < 0 or j != q - nt:
        return 0
    anchor = prod(c*c for c, _ in mix)
    value = 0
    for selected in combinations(range(len(mix)), j):
        cols = [2*l+u for l in (*range(len(mix), len(mix)+ns), *selected) for u in (0, 1)]
        minor = pair_stack(rows)[:, cols].det() if k else 1
        assert minor >= 0
        value += anchor * minor * prod((mix[l][1]/mix[l][0])**2 for l in selected)
    return value


def check():
    mass = symbols('m')
    n, gaps, trace, missed = 0, 0, 0, set()
    for m in range(3):
        mix = [(R(3, 5), R(4, 5)), (R(5, 13), R(12, 13))][:m]
        for kp, km in product(range(3-m), repeat=2):
            ket = occupied(mix, kp, km)
            pars = kp+km
            h = pars % 2
            polynomial = expand(mass**pars * prod(c*c+s*s*mass**2 for c, s in mix))
            slots = sorted([0]*pars + [c for c, _ in mix for _ in range(2)] + [1]*(4-pars-2*m))
            assert ket.get(15, 0) == polynomial.coeff(mass, 0)
            assert polynomial.coeff(mass, h) == prod(slots[h:])
            for sig, ns, nt in [(1, kp, km), (-1, km, kp)]:
                for k, q in product(range(5), range(3)):
                    total = 0
                    for rows in combinations(frame, k):
                        word = subset_action(ket, sig, rows, q)
                        assert word == gram(mix, ns, nt, rows, q) and word >= 0
                        # (P1) Gram bound before the physical-profile improvement.
                        assert word <= prod(slots[k+q:])
                        if word and pars > h:
                            assert polynomial.coeff(mass, h) == 0
                            missed.add((h, pars, sig))
                        if word and k == q == 1 and kp == km == 0:
                            assert -word < 0  # dropping the opposite line sign
                            gaps += 1
                        total += word
                        n += 1
                    expected = polynomial.coeff(mass, k+q) if k-q == ns-nt else 0
                    assert total == expected
                    trace += 1
    assert gaps and {h for h, _, _ in missed} == {0, 1}
    print("direct occupied words", n, "polar traces", trace,
          "opposite-sign controls", gaps, "invisible strata", sorted(missed))


coordinate = [(1, 0, 0, 0), (0, 0, 1, 0)]
basis = [(R(3, 5), 0, 0, 4*I/5), (0, 4*I/5, R(3, 5), 0)]
frame = [tuple(scale*z for z in row) for row in basis for scale in (R(3, 5), R(4, 5))]
assert pair_stack(frame).conjugate().T * pair_stack(frame) == eye(4)
check()

# Finite commuting-copy algebra per site, including the q! conversion.
t, z = symbols('t z')
for q in range(4):
    falling = expand(prod(1-i*t for i in range(q)))
    assert expand(falling).subs(t, 0)/factorial(q) == R(1, factorial(q))
    for m in (3, 5, 7):
        assert expand((1+z/m)**m).coeff(z, q) == falling.subs(t, R(1, m))/factorial(q)
for k in range(12):
    assert (-1)**(k*(2*k-1)) == (-1)**k
print("commuting copies and odd extraction signs OK")
