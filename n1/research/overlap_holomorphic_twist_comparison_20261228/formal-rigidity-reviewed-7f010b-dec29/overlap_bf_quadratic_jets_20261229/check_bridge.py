"""Source pins, exact free tensors and the two coefficient conversions."""

import hashlib
import subprocess
import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_bf import COUNTS, check, rank


def git(*args):
    return subprocess.run(["git", *args], cwd=HERE, check=True, capture_output=True).stdout


def pins():
    commit = None
    for line in (HERE/"sources.txt").read_text().splitlines():
        if " " not in line:
            commit = line
            continue
        blob, path = line.split()
        data = git("cat-file", "blob", f"{commit}:n1/research/{path}")
        check(hashlib.sha1(b"blob %d\0" % len(data)+data).hexdigest() == blob,
              'source pins', path)
    check(COUNTS['source pins'] == 16, 'source count')


# Gaussian integers. Matrix products use the bilinear spinor pairing.
Z, R, M, I, N = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
T = ((N, M, Z, Z), (Z, Z, I, M), (Z, Z, I, R), (I, M, Z, Z))
A = (Z, R, I, N, R, Z)
B = ((Z, M, I, I, R, Z), (Z, M, N, N, R, Z))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def scale(n, x):
    return n*x[0], n*x[1]


def plus(*terms):
    return sum(x for x, _ in terms), sum(y for _, y in terms)


def skew(entries):
    out = [[Z]*4 for _ in range(4)]
    for (i, j), a in zip(combinations(range(4), 2), entries, strict=True):
        out[i][j] = a
        out[j][i] = scale(-1, a)
    return out


def check_frame():
    for i, j in product(range(4), repeat=2):
        d = plus(*(mul(x, y) for x, y in zip(T[i], T[j], strict=True)))
        check(d == (2*int(i+j == 3)*(-1 if i in (1, 2) else 1), 0), 'spinor metric')
    for i, j in combinations(range(4), 2):
        d = plus(mul(T[0][i], T[3][j]), mul(T[0][j], T[3][i]),
                 scale(-1, mul(T[1][i], T[2][j])), scale(-1, mul(T[1][j], T[2][i])))
        check(d == Z, 'determinant')
    for i in range(4):
        check(plus(mul(T[0][i], T[3][i]), scale(-1, mul(T[1][i], T[2][i]))) == R,
              'determinant')
    # Compare every coefficient of pi^2 |x|^6 times the curvature covariance.
    for s, row in enumerate((*B, A)):
        a, b = skew(A), skew(row)
        ab = [[plus(*(mul(a[i][k], b[j][k]) for k in range(4)))
               for j in range(4)] for i in range(4)]
        trace = plus(*(ab[i][i] for i in range(4)))
        for i, j in product(range(4), repeat=2):
            c = plus(scale(2*int(i == j), trace), scale(-4, plus(ab[i][j], ab[j][i])))
            check(c == (scale(-16, mul(T[s][i], T[s][j])) if s < 2 else Z),
                  'opposite and equal curvatures', s, i, j)


# Exponent order (u_1,u_2,v_1,v_2). Each step computes the numerator
# over the next power of R = u_1 v_2 - u_2 v_1 by the quotient rule.
def advance(numer, power, axis):
    result = defaultdict(int)
    slot = 3-axis
    for index, c in numer.items():
        e = list(index)
        e[axis] += 1
        result[tuple(e)] -= 2*power*c
        if index[slot]:
            for i in (0, 1):
                e = list(index)
                e[slot] -= 1
                e[i] += 1
                e[3-i] += 1
                result[tuple(e)] += (-1)**(i+axis)*2*index[slot]*c
    return {k: v for k, v in result.items() if v}


def read_column(kind, slot, depth, first):
    out = {}
    for spin in range(2 if kind == 'J' else 1):
        e = [0]*4
        if kind == 'O':
            e[0] = 4
        if kind == 'J':
            e[0] = 2
            e[slot+2*spin] += 1
        base = {'O': 6, 'J': 5, 'G': 3}[kind]
        p = {tuple(e): 1}
        for j in range(depth):
            p = advance(p, base+j, int(j >= first))
        out.update({(spin, k): v for k, v in p.items()})
    return out


def check_readers():
    for depth in range(21):
        for kind in ('O', 'J', 'G'):
            cols = [read_column(kind, slot, depth, k)
                    for slot in range(2 if kind == 'J' else 1) for k in range(depth+1)]
            check(rank(cols) == len(cols), 'reader ranks', kind, depth)


def check_conversions():
    from fractions import Fraction as Q

    # Leading Laurent monomials. h stands for g^2/pi^2, s = sqrt(a),
    # z = exp(i theta). Powers include both unconstrained free amplitudes.
    from collections import Counter

    def monomial(coef, **powers):
        return Q(coef), Counter(powers)

    def product_of(*items):
        value, e = monomial(1)
        for x, y in items:
            value *= x
            e.update(y)
        return value, e

    charge = monomial(-1, s=1, z=1, x=1, f=-1)
    curvature = monomial(16, o=1, f=2)
    current = monomial(1, s=1, z=1, f=1, x=1)
    scalar = monomial(Q(1, 4), m=1, x=2)
    kappa = monomial(1, h=1, o=1)
    anomaly = monomial(Q(-3, 16), h=1, m=-1, z=2)
    tau = product_of(monomial(Q(-2, 3), s=2), anomaly)
    parameter = monomial(Q(-1, 32), h=1)
    check(product_of(kappa, current) == product_of(charge, curvature, parameter, monomial(2)),
          'signed curl')
    check(product_of(tau, scalar) == product_of(charge, current, parameter),
          'signed gradient')
    check(product_of(anomaly, monomial(Q(-16, 3), o=1, m=1, z=-2)) == kappa,
          'relative curvature')


if __name__ == "__main__":
    pins()
    check_frame()
    check_readers()
    check_conversions()
    print(dict(COUNTS))
    print('PASS', sum(COUNTS.values()), 'exact checks')
