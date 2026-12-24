"""Exact finite checks of folded time paths and boundary identities, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from sympy import I, Matrix, Rational, cancel, diag, eye, symbols, zeros


counts = Counter()


def check(name, value):
    if not value:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def equal(a, b):
    return (a-b).applyfunc(cancel) == zeros(a.rows, a.cols)


def folding():
    # Noncommuting right-angle rotations in the three real adjoint slots.
    one = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    links = (((1, 0, 0), (0, 0, -1), (0, 1, 0)),
             ((0, 0, 1), (0, 1, 0), (-1, 0, 0)),
             ((0, -1, 0), (1, 0, 0), (0, 0, 1)))

    def adj(a):
        return tuple(zip(*a))

    def mul(a, b):
        return tuple(tuple(x*p+y*q+z*r for p, q, r in adj(b))
                     for x, y, z in a)

    def scale(s, a):
        return tuple(tuple(s*x for x in row) for row in a)

    for a, b in product(links, repeat=2):
        check("rotation", mul(a, adj(a)) == one and Matrix(a).det() == 1)
        if a != b:
            check("order matters", mul(a, b) != mul(b, a))
    for k in range(2, 11):
        n = 2*k
        index = list(range(k)) + list(reversed(range(k)))
        inside = [links[(j+j//3) % 3] for j in range(k-1)]
        paths = [one]
        for u in inside:
            paths.append(mul(paths[-1], u))
        bonds = inside + [one] + [adj(u) for u in reversed(inside)] + [one]
        for start, direction, seam in product(range(n), (-1, 1), (k-1, n-1)):
            step, color, signed, spin = start, one, one, 1
            for length in range(1, 3*n+3):
                pos = (step if direction == 1 else step-1) % n
                u = bonds[pos] if direction == 1 else adj(bonds[pos])
                color = mul(color, u)
                signed = mul(signed, scale(-1 if pos == seam else 1, u))
                spin *= -1 if pos == seam else 1
                step += direction
                i, j = index[start], index[step % n]
                # Telescoping in the unfolded interval, in matrix order.
                check("folded transport", color == mul(adj(paths[i]), paths[j]))
                check("folded length", abs(i-j) <= length)
                winding = (step-seam-1)//n - (start-seam-1)//n
                check("thermal winding", spin == (-1 if winding % 2 else 1))
                check("common signed shift", signed == scale(spin, color))
                if length == n:
                    check("one circuit", color == one and signed == scale(-1, one))


def factors():
    h = Matrix([[2, 1+I, 0], [1-I, 3, 2], [0, 2, -2]])
    u = Matrix([[1, I], [0, 2], [1-I, 1]])
    for r in range(1, 8):
        t = u/Rational(r)
        b = h+I*t*t.H
        w = (t.H*b.inv()*t).expand()
        check("imaginary part", equal(w-w.H, -2*I*w.H*w))
        rotation = eye(2)-2*I*w
        check("isometry", equal(rotation.H*rotation, eye(2)))
        dilation = zeros(6)
        dilation[:3, 3:] = b
        dilation[3:, :3] = b.H
        check("dilation", equal(dilation**2, diag(b*b.H, b.H*b)))
        update = Matrix([[2*I, 1], [2, 1-I]])/r
        joined = b+t*update*t.H
        g = eye(2)+update*w
        check("boundary determinant", cancel(g.det()-joined.det()/b.det()) == 0)
        check("ordered correction", equal(g.inv(), eye(2)-update*t.H*joined.inv()*t))
        check("order sensitive", not equal(g.inv(), eye(2)-t.H*joined.inv()*t*update))
        check("joined response", equal(t.H*joined.inv()*t, w-w*g.inv()*update*w))


def filters():
    x, t = symbols("x t", positive=True)
    v = x*x+t*t
    a = x/v+t*t*x/(v*v)
    check("two-term tail", cancel(1/x-a-t**4/(x*v*v)) == 0)
    f = t**6/v**3
    check("three resolvents", cancel((1-f)/x-x/v*(1+t*t/v+t**4/v**2)) == 0)
    check("surviving mass", 1-Q(5, 3)/4 == Q(7, 12))
    for r in range(2, 11):
        b = diag(1, -3, 2, -5)/r
        e = diag(1, 0, 1, 0)
        s = Matrix([[1, 2, 0, 0], [2, -1, 3, 1], [0, 0, 1, -1], [1, 1, 2, 4]])
        s = diag(1, r, r*r, r**3)*s
        c = s*b*s.inv()
        low = s*e*s.inv()
        check("oblique projection", low**2 == low and low != low.H)
        f = (eye(4)+c**2).inv()**3
        g = eye(4)-f+low
        check("oblique determinant", g.det() == (eye(4)-(eye(4)+b**2).inv()**3+e).det())
        check("oblique split", c.inv() == g.inv()*(eye(4)-f)*c.inv()+g.inv()*low*c.inv())
    check("transmission cost", Q(69, 100)*3 == Q(207, 100))
    check("joined rank cost", Q(14, 5)-Q(77, 100) == Q(203, 100))
    check("exponential depth", Q(7, 10)-Q(69, 100) == Q(1, 100))


if __name__ == "__main__":
    folding()
    factors()
    filters()
    print(dict(counts))
    print("PASS", sum(counts.values()))
