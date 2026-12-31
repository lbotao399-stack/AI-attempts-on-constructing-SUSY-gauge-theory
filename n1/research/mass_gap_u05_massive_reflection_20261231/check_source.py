"""Exact four-mode exterior computation at rational heat eigenvalues.

A full Fock calculation and a separate Pfaffian expansion compare active
insertions, including two different contractions inside a single polynomial.
The model checks the finite algebra, not the gauge integral.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product

I = tuple(range(4))
OCC = (0, 1)
G = (1, 1, -1, -1)
MODES = [tuple(i for i in I if m >> i & 1) for m in range(16)]
C = [[-G[i]*(-1)**i if j == (i ^ 1) else 0 for j in I] for i in I]


def need(ok, reason):
    if not ok:
        raise SystemExit(f"FAIL {reason}")


def one(i, create, state):
    """Act on a sparse occupation vector in increasing order."""
    result = {}
    for w, a in state.items():
        if (i in w) == create:
            continue
        new = tuple(j for j in I if (j in w) != (i == j))
        result[new] = (-1)**sum(j < i for j in w)*a
    return result


def evolve_pair(state, i, create, scale):
    """The generator has square zero."""
    result = dict(state)
    for w, a in one(i, create, one(i+1, create, state)).items():
        result[w] = result.get(w, 0)+scale*a
    return result


def lift(t, start):
    """Exterior lift via minors, in place of exponentiating the Fock matrix."""
    @cache
    def minor(rows, cols):
        if not rows:
            return 1
        return sum((-1)**j*t[rows[0]][b]*minor(rows[1:], cols[:j]+cols[j+1:])
                   for j, b in enumerate(cols))
    return {v: sum(a*minor(v, w) for w, a in start.items() if len(w) == len(v))
            for v in MODES}


def active(w, state, r):
    phase = 1
    for i in reversed(w):
        if i not in OCC:
            state = one(i, False, state)
        else:
            state = one(i ^ 1, True, state)
            phase *= (-1)**i
    a = state.get(OCC, 0)
    if len(w) % 2:
        need(a == 0, "odd insertion")
        return 0
    return (-1)**(len(w)//2)*phase*r**len(w)*a


def basis(c, s, x, y):
    # Rotation between the two spin pairs. It commutes with the symplectic form.
    u = ((c, -s), (s, c))
    return [[sum(u[i//2][d]*u[j//2][d]*z for d, z in enumerate((x, y)))
             if i % 2 == j % 2 else 0 for j in I] for i in I]


def ordered(kernel):
    @cache
    def pf(w):
        if not w:
            return 1
        return sum((-1)**(j-1)*kernel[w[0]][w[j]]*pf(w[1:j]+w[j+1:])
                   for j in range(1, len(w)))

    def coefficient(w):
        if len(w) % 2 or len(w) != len(set(w)):
            return 0
        tail = tuple(i for i in I if i not in w)
        v = w+tail
        sign = (-1)**sum(x > y for j, x in enumerate(v) for y in v[j+1:])
        # In this single four-mode block Pf(C) = -1. Orient the local
        # Berezin read to have unit vacuum at the identity kernel.
        return F(sign)*pf(tail)/(C[0][1]*C[2][3])

    @cache
    def read(prefix, w):
        if not w:
            return coefficient(prefix)
        return read(prefix+w[:1], w[1:])-sum(
            (-1)**(j-1)*C[w[0]][w[j]]*read(prefix, w[1:j]+w[j+1:])
            for j in range(1, len(w)) if C[w[0]][w[j]])
    return coefficient, lambda w: read((), w)


def evaluate(c, s, x, y):
    heat = basis(c, s, x, y)
    v = lift(heat, evolve_pair(evolve_pair({(): 1}, 0, True, 1), 2, True, 1))
    u = basis(c, s, (x*x-1)/(x*x+1), (y*y-1)/(y*y+1))
    d = [[(F(i == j)+G[i]*u[i][j])/2 for j in I] for i in I]
    z = (1+x*x)*(1+y*y)
    mistakes = [0]*3
    count = 0
    for r in map(F, ("1", "3/4", "1/2", "1/5")):
        m = 1-r*r
        ket = evolve_pair(evolve_pair(v, 0, True, m), 2, False, -m)
        kernel = [[sum(C[i][l]*(m*(l == j)+r*r*d[l][j]) for l in I)
                   for j in I] for i in I]
        need(all(kernel[i][j] == -kernel[j][i] for i, j in product(I, repeat=2)),
             "skew orientation")
        coefficient, normal = ordered(kernel)
        need(normal(()) > 0, "soft vacuum")
        for k in range(5):
            for w in product(I, repeat=k):
                left = active(w, ket, r)
                need(left == z*normal(w), (c, x, y, m, w))
                count += 1
                if m:
                    mistakes[0] += left != z*coefficient(w)
                    mistakes[1] += left != active(w, ket, 1)
                    mistakes[2] += left != z*r**k*normal(w)
    return count, mistakes


def main():
    count, bad = 0, [0]*3
    for c, s in [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(5, 13), F(-12, 13))]:
        for x, y in [(F(1), F(1)), (F(2), F(1, 2)), (F(1, 7), F(3))]:
            total, failures = evaluate(c, s, x, y)
            count += total
            bad = [a+b for a, b in zip(bad, failures)]
    need(count == 12276 and min(bad) > 0, "sensitivity")
    print(f"PASS {count} rational equalities, erroneous variants caught {bad}")


if __name__ == "__main__":
    main()
