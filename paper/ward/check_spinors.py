#!/usr/bin/env python3
"""Cross-check Paper.Step24 against Paper.Target with Gaussian integers.

Run with the repository root (or formal/overlay/Paper) as the sole argument.
Reads the Lean matrices. All other conventions are independently transcribed.
No Lean installation required. Tests tensor coefficients, not continuum limits.
"""
import re
from hashlib import sha256
import sys
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path


@dataclass(frozen=True)
class G:
    a: int
    b: int = 0

    def __add__(x, y):
        return G(x.a+y.a, x.b+y.b)

    def __mul__(x, y):
        return G(x.a*y.a - x.b*y.b, x.a*y.b + x.b*y.a)

    def __neg__(x):
        return G(-x.a, -x.b)

    def bar(x):
        return G(x.a, -x.b)


zero, one, i = G(0), G(1), G(0, 1)
D = range(4)
pairs = list(combinations(D, 2))


def equal(a, b, *where):
    if a != b:
        raise ValueError(f"mismatch at {where}: {a} != {b}")


def literal_matrices(root, source, name, n, count):
    src = (root / (source + '.lean')).read_text(encoding='utf-8')
    body, = re.findall(r'^def ' + name + r' [^=]* :=\s*(.*?)(?=\n/|\n\n|\Z)', src, re.M | re.S)
    bodies = re.findall(r'!!\[([^\]]*)\]', body)
    equal(len(bodies), count, source, name)
    tokens = {'0': zero, '1': one, '-1': -one, 'I': i, '-I': -i, 'Complex.I': i, '-Complex.I': -i}
    out = []
    for raw in bodies:
        rows = [[tokens[t.strip()] for t in row.split(',')] for row in raw.split(';')]
        equal([len(row) for row in rows], [n]*n, name)
        out.append(rows)
    return out


def matrix(n, f):
    return [[f(a, b) for b in range(n)] for a in range(n)]


def eye(n):
    return matrix(n, lambda a,b: one if a == b else zero)


def scale(c, x):
    return [[c*v for v in row] for row in x]


def add(*xs):
    return matrix(len(xs[0]), lambda a,b: sum((x[a][b] for x in xs), zero))


def mul(x, y):
    return matrix(len(x), lambda a,b: sum((x[a][k]*y[k][b] for k in range(len(x))), zero))


def tr(x):
    return sum((x[k][k] for k in range(len(x))), zero)


def transpose(x):
    return [list(row) for row in zip(*x)]


def bar(x):
    return [[v.bar() for v in row] for row in x]


def dagger(x):
    return transpose(bar(x))


def wedge(g, r, s):
    return add(mul(g[r], g[s]), scale(-one, mul(g[s], g[r])))


# Detect transcription drift for the formulas the Python path does not read.
# Each hash pins one normalized source excerpt. This is a guard on the
# supported notation, not a parser or a claim of Lean equivalence.
def check_sources(root):
    def read(name):
        return (root / (name + '.lean')).read_text(encoding='utf-8')

    def section(text, start, end):
        equal(text.count(start), 1, 'anchor', start)
        body, sep, _ = text.split(start, 1)[1].partition(end)
        if not sep:
            raise ValueError('missing end anchor ' + end)
        return re.sub(r'/\-.*?\-/', '', start + body, flags=re.S)

    target, step = read('Target'), read('Step24')
    parts = {
        'spinor conventions': section(target, 'def metric ', 'structure QuantumTheory'),
        'translation generator': section(target, 'def QuantumTheory.momentum ', 'def QuantumTheory.word '),
        'Wick rotation': section(target, 'def euclidean ', 'def QuantumTheory.schwinger '),
        'supercurrent': section(target, 'def QuantumTheory.supercurrent ', 'def IsChargeSequence '),
        'charges': section(target, 'structure Supersymmetry ', 'def TimeOrdered '),
        'current': section(step, 'def current ', 'def breaking '),
        'projector': section(step, 'def half ', '\n'),
        'finite contacts': section(step, 'theorem step24 ', ':= by'),
    }
    expected = {
        'spinor conventions': '646e37040d12018a9614f7641a281e4365bf715effd18631f10e690ec668f14c',
        'translation generator': '6e598cf8fcfba8c7f005079e0204deefd5d734e34ebb11a1aab179e29b2c3d40',
        'Wick rotation': '516e6c4f1ba4d4d5560ca8572afca24c7bd7d94d4f3d6558a46b721febdfa6bb',
        'supercurrent': 'a202fa3b45fefdc03c361e9d154aafda6bcde6ad3434085ad358c9a1e93bd1cc',
        'charges': '6e2f07b0b7bc99095363fca5ab28be0d0f007b904e95e9a1535de315028b2d2d',
        'current': '7dee5571f00d36c2b0456527d256a0c4c2dbc33d1735231b78d0074862af7f64',
        'projector': 'c4a36b487f716fc1e844c7d081eb4a349f875b64afda88c24d99ca3941600e1c',
        'finite contacts': '7eec237e97723d999feb96d5388f907a546a670d21991f34ecfe23545b9422c9',
    }
    for label, code in parts.items():
        digest = sha256(' '.join(code.split()).encode()).hexdigest()
        equal(digest, expected[label], label, 'changed Lean definitions require review')


def load(root):
    if (root/'formal/overlay/Paper').is_dir():
        root = root/'formal/overlay/Paper'
    check_sources(root)
    sigma = literal_matrices(root, 'Step01', 'pauli', 2, 3) + [eye(2)]
    eucl = literal_matrices(root, 'Step02', 'gamma', 4, 4)
    chirality, = literal_matrices(root, 'Step02', 'gammaFive', 4, 1)
    charge, = literal_matrices(root, 'Symmetry', 'chargeConj', 4, 1)
    return sigma, eucl, chirality, charge


def check(sigma, eucl, chirality, charge):
    gamma = [scale(i, g) for g in eucl[:3]] + [eucl[3]]
    eta = [-one, -one, -one, one]
    # Dagger reverses the order of two Grassmann fields. Use twice the
    # projectors throughout so all arithmetic stays in the Gaussian integers.
    B = scale(-one, transpose(mul(charge, eucl[3])))
    P = [add(eye(4), scale(sign, chirality)) for sign in [-one, one]]
    equal(mul(bar(B), B), eye(4), 'Majorana involution')
    for u in [0, 1]:
        equal(mul(mul(transpose(B), dagger(mul(charge, P[u]))), B),
              mul(charge, P[1-u]), 'bilinear dagger', u)
    # Six independent antisymmetric tensor components. This includes both
    # orders (r,s),(s,r), without a 1/2. Time is 3 and t = -i tau.
    wick = [one, one, one, -i]
    for r,s in pairs:
        E = scale(wick[r]*wick[s], wedge(eucl,r,s))
        M = wedge(gamma,r,s)
        for u in [0, 1]:
            # Step24 omits beta here. Contact is checked on upper rows only.
            rhs = scale(G(2) if u else zero, M)
            equal(scale(-one, mul(E,P[u]))[:2], rhs[:2], 'contact', r,s,u)
        for m in D:
            for side, pair in [('classical',mul(E,eucl[m])), ('second',mul(eucl[m],E))]:
                rhs = mul(M,gamma[m]) if side == 'classical' else mul(gamma[m],M)
                equal(scale(wick[m],pair), scale(i,rhs), 'divergence', r,s,m,side)

    # A real basis of sl(2,C). t acts on the upper spinor and -t† on the lower.
    for j,phase in product(range(3), [one,i]):
        t = scale(phase,sigma[j])
        td = dagger(t)
        d = matrix(4, lambda a,b: t[a][b] if max(a,b)<2 else
                   (-td[a-2][b-2] if min(a,b)>=2 else zero))
        equal(mul(bar(d),B),mul(B,d), 'Majorana covariance',j,phase)
        # Twice the Lorentz generator from Target.lorentz, without rounding.
        L = matrix(4, lambda a,b: eta[a]*eta[b]*tr(mul(sigma[a],add(
            mul(t,sigma[b]),mul(sigma[b],td)))))
        for a,b in product(D,repeat=2):
            equal(L[a][b].b,0,'real',a,b)
            equal(eta[a]*L[a][b],-eta[b]*L[b][a],'metric',a,b)
        # U Q U^-1 uses A^-1. U P_a U^-1 uses Lambda^b_a P_b.
        for a in D:
            equal(scale(G(-2),add(mul(t,sigma[a]),mul(sigma[a],td))),
                  add(*(scale(L[a][b],sigma[b]) for b in D)), 'Q Q†',j,phase,a)
        for m in [None,*D]:
            for side in ([0] if m is None else [0,1]):
                def tensor(r,s,k=m):
                    H = wedge(gamma,r,s)
                    return H if k is None else (mul(gamma[k],H) if side else mul(H,gamma[k]))
                for r,s in pairs:
                    H = tensor(r,s)
                    lhs = add(*(scale(L[r][k],tensor(k,s)) for k in D),
                              *(scale(L[s][k],tensor(r,k)) for k in D), scale(G(-2),mul(H,d)))
                    rhs = scale(G(-2),mul(d,H))
                    if m is not None:
                        rhs = add(rhs, *(scale(-L[m][k], tensor(r,s,k)) for k in D))
                    equal(lhs,rhs,'covariance',j,phase,r,s,m,side)


if __name__ == '__main__':
    sigma, eucl, chirality, charge = load(Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd())
    check(sigma, eucl, chirality, charge)
    # Negative controls touch the mathematical input after source checks.
    for label, pauli, g5, expected in [
        ('exchange P+ and P-', sigma, scale(-one, chirality), 'contact'),
        ('exchange Weyl handedness', [scale(-one, s) for s in sigma[:3]] + [sigma[3]],
         chirality, 'covariance'),
    ]:
        try:
            check(pauli, eucl, g5, charge)
        except ValueError as error:
            if repr(expected) not in str(error):
                raise
        else:
            raise ValueError('undetected negative control: ' + label)
    print('PASS: exchanging chiral projectors or reversing all Pauli signs is detected.')
    print('PASS: both bilinear adjoints, 12 contact and 48 divergence coefficient tests,')
    print('6 Majorana, 24 Q Q† and 324 tensor covariance identities on a real Lie algebra basis.')
