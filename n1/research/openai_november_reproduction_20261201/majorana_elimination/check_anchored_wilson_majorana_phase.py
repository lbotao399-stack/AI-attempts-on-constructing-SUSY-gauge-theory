"""Rational determinant winding for sparse, noncommuting Cayley matrices."""
from functools import cache

import sympy as sp


def reduced_sign(h, chirality, insert, start, end):
    # Each real mode occurs in an original skew pair. The determinant below
    # is one copy of the physically doubled complex winding.
    eye = sp.eye(insert.cols)
    p = insert * insert.T

    @cache
    def sample(m):
        physical = h + m * chirality
        inverse = (physical + sp.I * p).inv()
        u = (eye - 2 * sp.I * insert.T * inverse * insert).applyfunc(sp.cancel)
        assert (u.H * u - eye).applyfunc(sp.cancel).is_zero_matrix
        assert len((eye + u).nullspace()) == len(physical.nullspace())
        return u, sum(sp.expand_complex(x * x.conjugate()).expand() for x in inverse)

    if (eye + sample(end)[0]).det().expand(complex=True) == 0:
        assert (h + end * chirality).det() == 0
        return 0, 0, 0

    def mesh(a, b):
        # Neumann radius for every intermediate real mass, using ||gamma5||=1.
        if (b-a)**2 * sample(a)[1] <= sp.Rational(1, 25):
            return [b]
        midpoint = (a+b)/2
        return mesh(a, midpoint) + mesh(midpoint, b)

    path = [start] + mesh(start, end)
    points = [eye] + [sample(m)[0] for m in path] + [eye]
    commutators = [x*y-y*x for x, y in zip(points, points[1:])]
    noncommuting = any(any(sp.cancel(z) for z in comm) for comm in commutators)
    # det((1-t)X+tY) is quadratic here; interpolate at 0, 1/2, 1.
    t = sp.Symbol("t", real=True)
    edges = []
    for left, right in zip(points, points[1:]):
        a, b, mid = (sp.expand_complex(x.det()).expand() for x in (left, right, (left+right)/2))
        edges.append(sp.expand((1-t)*a + t*b + 2*t*(1-t)*(2*mid-a-b)))

    # Rotate the counting ray clear of every vertex and tangent. All roots
    # and sign decisions below are real algebraic numbers or rationals.
    for tilt in range(1, 100):
        winding = 0
        for edge in edges:
            real, imag = sp.expand_complex((1+tilt*sp.I)*edge).expand().as_real_imag()
            if imag.subs(t, 0) == 0 or imag.subs(t, 1) == 0:
                break
            roots = sp.polys.polytools.real_roots(imag, multiple=False) if imag.has(t) else []
            if any(mult != 1 for root, mult in roots if 0 < root < 1):
                break
            for root, _ in roots:
                if 0 < root < 1:
                    x = real.subs(t, root)
                    assert x != 0
                    if x > 0:
                        winding += int(sp.sign(sp.diff(imag, t).subs(t, root)))
        else:
            sign = -1 if winding % 2 else 1
            original = sp.sign((h + start*chirality).det() * (h + end*chirality).det())
            assert sign == original
            return sign, len(path)-1, int(noncommuting)
    raise AssertionError("could not find a transverse ray")


def check():
    z = sp.Integer
    h = sp.Matrix([[1, 1, 1, 0], [1, 2, 0, 1], [1, 0, 0, 0], [0, 1, 0, -2]])
    chirality = sp.diag(1, -1, 1, -1)
    insert = sp.eye(4)[:, :2] * sp.diag(1, sp.Rational(3, 4))
    steps = 0
    for end in (z(1), z(0)):
        sign, count, noncommuting = reduced_sign(h, chirality, insert, z(2), end)
        assert noncommuting and sign == (-1 if end == 1 else 1)
        steps += count

    # This independent pencil has a zero at a midpoint. The second example
    # has two simultaneous crossings with opposite slopes.
    for h, end, expected in [(sp.diag(0, 2), -1, -1), (sp.zeros(2), -1, 1), (sp.zeros(2), 0, 0)]:
        sign, count, _ = reduced_sign(h, sp.diag(1, -1), sp.eye(2), z(1), z(end))
        assert sign == expected
        steps += count
    print(f"5 exact winding/zero tests; {steps} certified mass steps; both signs and simultaneous crossings")


if __name__ == "__main__":
    check()
