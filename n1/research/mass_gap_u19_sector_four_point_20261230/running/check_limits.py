"""Independent finite check of the physical reflection and both normalized free blocks."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy

ref = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check_reflection.py"))
matrix, mul, require = ref["matrix"], ref["mul"], ref["require"]


def spin():
    # Time comes first. These are finite Gaussian integers in the proof basis.
    sigma = (((1, 0), (0, 1)), ((0, 1), (1, 0)),
             ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
    g = tuple(matrix(lambda i, j:
                     0 if i//2 == j//2 else sigma[k][i % 2][j % 2] *
                     (1 if not k else (1j if i < 2 else -1j)))
              for k in range(4))
    j2 = ((0, 1), (-1, 0))
    c = matrix(lambda i, j: (0 if i//2 != j//2 else
                              (-1 if i < 2 else 1)*j2[i % 2][j % 2]))
    ci = matrix(lambda i, j: -c[i][j])
    ch = mul(mul(g[0], g[1]), mul(g[2], g[3]))
    fields = [matrix(lambda i, j: c[i][j] if i//2 == a else 0) for a in (0, 1)]
    fields.extend(mul(mul(c, a), ch) for a in g)
    return g, ci, mul(c, g[0]), fields


def reflected(s, b):
    st = matrix(lambda i, j: s[j][i])
    minus = matrix(lambda i, j: -b[i][j].conjugate())
    return mul(mul(st, minus), s)


def basis(s, fields):
    raw = [fields[1], fields[0], fields[2]]
    raw.extend(matrix(lambda i, j: -a[i][j]) for a in fields[3:])
    require([reflected(s, b) for b in fields] == raw, "reflection signs")
    pos, neg = fields[:2]
    real = [matrix(lambda i, j: pos[i][j] + neg[i][j]),
            matrix(lambda i, j: 1j*(pos[i][j] - neg[i][j])), fields[2]]
    real.extend(matrix(lambda i, j: 1j*a[i][j]) for a in fields[3:])
    for a in real:
        require(reflected(s, a) == a, "physical adjoint")
        require(matrix(lambda i, j: -a[j][i]) == a, "antisymmetry")
    return real


def coefficients(a):
    return [(i, j, a[i][j]) for i, j in product(range(4), repeat=2) if a[i][j]]


def evaluate(a, b, k):
    # Twice the Wick pairing, with the power of distance left out.
    return -3*sum(z*w*k[i][m]*k[j][n] for i, j, z in a for m, n, w in b)


def expected(x, n, a, b):
    if min(a, b) < 2:
        return n*int(a == b)
    i, j = a - 2, b - 2
    return (1 if not i else 1j)*(1 if not j else 1j)*(2*x[i]*x[j] - n*int(i == j))


def check():
    g, ci, s, fields = spin()
    w = list(map(coefficients, basis(s, fields)))
    count = polar = 0
    for x in product(range(-2, 3), repeat=4):
        n = sum(t*t for t in x)
        if n == 0:
            continue
        k = mul(matrix(lambda i, j: sum(x[t]*g[t][i][j] for t in range(4))), ci)
        for a, b in product(range(6), repeat=2):
            # Each normalized bilinear has an additional 1/sqrt(6).
            pair = evaluate(w[a], w[b], k)
            want = expected(x, n, a, b)
            require(pair == 12*want, (x, a, b, pair, want))
            count += 1
            if any(x[1:]) or x[0] <= 0:
                continue
            for z in (1, -1, 1j, -1j):
                mixed = lambda c: w[a] + [(i, j, c*u) for i, j, u in w[b]]
                value = evaluate(mixed(z.conjugate()), mixed(z), k)
                require(value.imag == 0 and value.real.is_integer(), "nonreal point")
                left = Q(int(value.real), 12 * n**4)
                right = Q(2 + 2*int(z.real)*int(a == b), x[0]**6)
                require(left == right, (x, a, b, z, left, right))
                polar += 1
    # All preceding Gaussian-integer sums are exact. Even a dense coefficient
    # sum has 256 terms with four factors of magnitude at most eight each.
    require((count, polar) == (22464, 288), (count, polar))
    print("PASS 6 adjoints, 22464 entries at 624 offsets, 288 polarizations at gaps 1 and 2")


if __name__ == "__main__":
    check()
