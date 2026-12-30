"""Exact port-to-real color basis comparison and ordered Berezin cross-check."""
import ast
import hashlib
import itertools
import json
import re
import sys
from functools import lru_cache
from pathlib import Path

import sympy as sp

here = Path(__file__).resolve().parent
i = sp.I
I, J, K = (sp.Matrix([[0, -i], [-i, 0]]), sp.Matrix([[0, -1], [1, 0]]),
           sp.diag(-i, i))
Q = sp.Matrix([[i, 1, 0], [0, 0, -sp.sqrt(2)*i], [-i, 1, 0]])/sp.sqrt(2)
G = sp.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
B = sp.Matrix([[1, 0, 0], [0, 1/sp.sqrt(2), 0], [0, 1/sp.sqrt(2), 0], [0, 0, 1]])
P = sp.kronecker_product(sp.eye(4), Q)
assert Q.det() == -1 and Q.H*Q == sp.eye(3) and Q.T*G*Q == sp.eye(3)
assert P.det() == 1


def square(a):
    return (B.T*sp.kronecker_product(a, a)*B).expand()


def read_pinned_polynomial(src, a):
    """Read a fixed nine-entry polynomial locally. Only + and * on atoms."""
    body = src.split('def each (', 1)[1].split('!![', 1)[1].split(']', 1)[0]
    values = {'rt': sp.sqrt(2)}
    for l, k in itertools.product(range(2), repeat=2):
        values[f'x{l}{k}'] = a[l, k]

    def parse(node):
        if isinstance(node, ast.Name):
            return values[node.id]
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            l, r = parse(node.left), parse(node.right)
            return l+r if isinstance(node.op, ast.Add) else l*r
        raise ValueError("unexpected polynomial syntax")

    body = re.sub(r'A ([01]) ([01])', r'x\1\2', body)
    return sp.Matrix([[parse(ast.parse(expr.strip(), mode='eval').body)
                       for expr in row.split(',')] for row in body.split(';')])


def check_port(project):
    pins = json.loads((here / 'port-pins.json').read_text())
    for mod, expected in pins['module_sha256'].items():
        path = project / (mod.replace('.', '/') + '.lean')
        assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, mod
    for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        assert hashlib.sha256((project / name).read_bytes()).hexdigest() == pins['sha256']['project/'+name]
    symbols = sp.Matrix(2, 2, sp.symbols('a:4'))
    src = (project / 'YM/CF/Matter/Rep.lean').read_text()
    assert (read_pinned_polynomial(src, symbols) - square(symbols)).expand() == sp.zeros(3)
    form = (project / 'YM/CF/Matter/Pair.lean').read_text()
    nums = form.split('def pairing :', 1)[1].split('!![', 1)[1].split(']', 1)[0]
    assert sp.Matrix([[int(x) for x in row.split(',')] for row in nums.split(';')]) == G
    print(f"Port {pins['port']} checked {len(pins['module_sha256'])} modules, manifest, each and pairing")


def symbolic():
    v = sp.symbols('v:4', real=True)
    a = v[0]*sp.eye(2)+v[1]*I+v[2]*J+v[3]*K
    assert (a*a.H).expand() == sum(z*z for z in v)*sp.eye(2)
    assert a.det().expand() == sum(z*z for z in v)
    # No coefficient reduction needed, even off the unit sphere.
    ad = sp.Matrix(3, 3, lambda j, k: -((I,J,K)[j]*a*(I,J,K)[k]*a.H).trace()/2)
    assert (Q.H*square(a)*Q - ad).expand() == sp.zeros(3)
    assert (square(a) - square(-a)).expand() == sp.zeros(3)
    assert (square(a).T*G*square(a) - a.det()**2*G).expand() == sp.zeros(3)
    C = sp.diag(J, -J)
    assert P.T*sp.kronecker_product(C, G)*P == sp.kronecker_product(C, sp.eye(3))
    print("Symbolic quaternion: adjoint, arbitrary signs, charge form, det(Q)=-1, det(1_spin ⊗ Q)=1")


def pf(a):
    @lru_cache(None)
    def recur(ix):
        if not ix:
            return 1
        return sum((-1)**(k-1)*a[ix[0], ix[k]]*recur(ix[1:k]+ix[k+1:])
                   for k in range(1, len(ix)) if a[ix[0], ix[k]] != 0)
    return recur(tuple(range(a.rows)))


def top(a, rows):
    """Independent exterior multiplication of rows followed by all pair factors."""
    v = {0: 1}

    def append(w, item, scale):
        for j in item:
            if w & (1 << j):
                return
            if (w >> j).bit_count() % 2:
                scale = -scale
            w |= 1 << j
        z[w] = z.get(w, 0) + scale

    for row in rows:
        z = {}
        for w, h in v.items():
            for j, b in enumerate(row):
                if b:
                    append(w, [j], h*b)
        v = z
    for j, k in itertools.combinations(range(a.rows), 2):
        if a[j, k]:
            z = v.copy()
            for w, h in v.items():
                append(w, [j, k], h*a[j, k])
            v = z
    return v.get((1 << a.rows)-1, 0)


def coefficients():
    # One site checks the algebraic basis and orientation, not an even torus spectrum.
    c = sp.kronecker_product(sp.diag(J, -J), sp.eye(3))
    assert pf(c) == -1 and pf(sp.diag(c,c)) == 1
    count = 0
    for null in (0, 2, 4, 12):
        a = sp.diag(sp.zeros(null), *[k*J for k in range(1, 1+(12-null)//2)])
        for indices in ([], [1], [0,1], [1,0], [0,0], [1,2,0,3], list(range(12))):
            m = len(indices)
            rows = [sp.eye(12).row(j) for j in indices]
            r = sp.Matrix.vstack(*rows) if rows else sp.zeros(0,12)
            def bordered(x, y):
                return sp.zeros(m).row_join(y).col_join((-y.T).row_join(x))
            z = top(a, rows)
            sign = (-1)**(m*(m-1)//2)
            assert z == sign*pf(bordered(a, r))
            assert sp.expand(z - sign*pf(bordered(P.conjugate()*a*P.H, r*P.H))) == 0
            if null == 2 and indices == [0,1]:
                assert z and not pf(a)
            count += 1
    print(f"Ordered exterior and both bordered bases agree on {count} cases including vacuum zero")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if len(sys.argv) == 2:
        check_port(Path(sys.argv[1]))
    symbolic()
    coefficients()
