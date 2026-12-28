"""Independent triangle expansion, component relations and jet ranks for twist.md.

Run python3 -I -B -W error check_twist.py from any directory.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

jet = run_path(str(Path(__file__).with_name("twist.py")))
Twist, zero, x, y, kernel, add = (jet[k] for k in ("Twist", "ZERO", "E1", "E2", "kernel", "plus"))
put, lin, mul, mono, diff = (jet[k] for k in ("put", "lin", "multiply", "monomial", "derivative"))


def jets(n):
    return [(n-i, i) for i in range(n+1)]


def factorial2(a):
    return factorial(a[0])*factorial(a[1])


def subindices(a):
    for i, j in product(range(a[0]+1), range(a[1]+1)):
        yield (i, j), (a[0]-i, a[1]-j)


def taylor(i, j):
    """Direct coefficient in (3.9), with no triangle integration."""
    out = {}
    for r, rem_i in subindices(i):
        for s, rem_j in subindices(j):
            for u, v in subindices(rem_i):
                for p, q in subindices(rem_j):
                    n = sum(u)+sum(p)
                    m = sum(v)+sum(q)
                    c = F((-1)**(sum(u)+sum(q)) * factorial2(i)*factorial2(j)
                          * factorial(n)*factorial(m),
                          factorial2(r)*factorial2(s)*factorial2(u)*factorial2(v)
                          * factorial2(p)*factorial2(q)*factorial(n+m+2))
                    a = add(add(r, u), p)
                    b = add(add(s, v), q)
                    for sign, e1, e2 in [(1, x, y), (-1, y, x)]:
                        key = (add(a, e1), add(b, e2))
                        out[key] = out.get(key, 0)+sign*c
    return {k: v for k, v in out.items() if v}


def rank(ops):
    pivots = {}
    for operator in ops:
        col = operator.copy()
        while col:
            p = min(col)
            if p not in pivots:
                pivots[p] = {w: F(v, col[p]) for w, v in col.items()}
                break
            col = lin((1, col), (-col[p], pivots[p]))
    return len(pivots)


def eps(w):
    return (-1)**sum(a > b for a, b in combinations(w, 2))


def su2():
    # E = complexified real quaternion line. Right multiplications span End_G(E).
    a = range(3)
    f = {w: eps(w) for w in permutations(a)}
    ts, right = [], [{(i, i): 1 for i in range(4)}]
    for b in a:
        corner = {(i+1, j+1): f[b, j, i] for i, j in permutations(a, 2)
                  if b != i and b != j}
        edge = {(b+1, 0): 1, (0, b+1): -1}
        ts.append({k: F(v, 2) for k, v in (corner | edge).items()})
        right.append(edge | {k: -v for k, v in corner.items()})
    return Twist(3, f), Twist(3, f, ts), right


def gauge(t, k, l, i=zero, j=zero):
    return lin(*[(1, mono((k, a, i), (l, a, j))) for a in t.ad])


def matter(r, k="p", l="g", i=zero, j=zero):
    return lin(*[(t, mono((k, a, i), (l, b, j))) for (a, b), t in r.items()])


def shell(t, right, n):
    # All invariant bilinear contractions, including both jet assignments.
    for a in range(n+1):
        for i, j in product(jets(a), jets(n-a)):
            for k, l in ("bb", "bc", "cc"):
                if j == zero and l == "c" or i == zero and k == "c":
                    continue
                yield gauge(t, k, l, i, j)
            for r in right:
                for k, l in ("gg", "pp", "pg"):
                    yield matter(r, k, l, i, j)


def descendants(ops, degree):
    for op in ops:
        for a, b in jets(degree):
            out = op
            for axis in [x]*a+[y]*b:
                out = diff(out, axis)
            yield out


class Triangles(unittest.TestCase):
    def test_shifted_pair(self):
        for n in range(7):
            for a in range(n+1):
                for i, j in product(jets(a), jets(n-a)):
                    out = {(u, v): c for u, v, c in kernel(i, j)}
                    self.assertEqual(out, taylor(i, j))
                    self.assertEqual(out, {(v, u): -c for u, v, c in kernel(j, i)})
                    for d in (x, y):
                        total = {}
                        for u, v, c in kernel(i, j):
                            jet["collect"](total, (add(u, d), v), c)
                            jet["collect"](total, (u, add(v, d)), c)
                        both = {}
                        for u, v, c in kernel(add(i, d), j)+kernel(i, add(j, d)):
                            jet["collect"](both, (u, v), c)
                        self.assertEqual(both, total)

    def test_graded_identities(self):
        _, t, _ = su2()
        fields = [(k, a) for k in "bcpg" for a in range(3+int(k in "pg"))]
        for u, v in combinations_with_replacement(fields, 2):
            for i, j in ((zero, zero), (x, y)):
                op = mono(u+(i,), v+(j,))
                self.assertFalse(t.q0(t.q0(op)))
                self.assertFalse(lin((1, t.q1(t.q0(op))), (1, t.q0(t.q1(op)))))
                self.assertFalse(t.q1(t.q1(op)))
        for n in range(4):
            for k, l in ("bb", "bc", "pp", "pg", "bp", "bg"):
                for i, j in product(jets(n), jets(3-n)):
                    op = mono((k, 0, i), (l, 1, j))
                    self.assertFalse(t.q1(t.q1(op)))
        # A word with both matter and adjoint slots, where selection signs matter.
        op = mono(("p", 1, y), ("b", 1, x), ("c", 0, x),
                  ("g", 2, zero), ("p", 3, zero))
        self.assertTrue(t.q1(op))
        self.assertFalse(t.q0(t.q0(op)))
        self.assertFalse(lin((1, t.q1(t.q0(op))), (1, t.q0(t.q1(op)))))

    def test_relative_ranks(self):
        pure, sqcd, right = su2()
        for t, reps in [(pure, []), (sqcd, right)]:
            b = gauge(t, "b", "b")
            s = gauge(t, "c", "c", x, y)
            j1, j2 = [gauge(t, "b", "c", j=d) for d in (x, y)]
            if reps:
                k = matter(reps[0])
                self.assertEqual(t.q1(k), s)
                self.assertTrue(t.q0(b))
                self.assertTrue(t.q0(j1))
                for r in reps[1:]:
                    self.assertFalse(t.q1(matter(r)))
                zero_derivs = ([matter(r) for r in reps] + [matter(reps[0], "g", "g")]
                               + [matter(r, "p", "p") for r in reps[1:]])
                currents = [lin((1, j), (-1, matter(reps[0], j=d)),
                                (F(-1, 2), diff(k, d))) for j, d in zip((j1, j2), (x, y))]
                for current in currents:
                    self.assertFalse(t.q0(current))
                    self.assertFalse(t.q1(current))
            else:
                zero_derivs, currents = [b], [j1, j2]
                self.assertEqual(t.q1(b), lin((2, diff(j1, y)), (-2, diff(j2, x))))
                self.assertEqual(t.q1(j1), diff(s, x))
                self.assertEqual(t.q1(j2), diff(s, y))
            for n in range(5):
                basis = list(shell(t, reps, n))
                predicted = (list(descendants(zero_derivs, n))
                             + list(descendants(currents, n-1)) + list(descendants([s], n-2)))
                self.assertEqual(rank(predicted), len(predicted))
                self.assertTrue(all(not t.q0(op) for op in predicted))
                dim = rank(basis)-rank(t.q0(op) for op in basis)
                self.assertEqual(dim, len(predicted), (bool(reps), n))
                expected = n+1 if reps or n == 0 else 2*(n+1)
                self.assertEqual(rank(t.q1(op) for op in predicted), expected)

    def test_su2_four_letters(self):
        t, _, _ = su2()
        b = gauge(t, "b", "b")
        b2 = mul(b, b)
        # Sum over the active cross pairs. Applying an ordinary Leibniz rule fails.
        self.assertFalse(t.q0(b2))
        self.assertNotEqual(t.q1(b2), lin((2, mul(b, t.q1(b)))))
        sq = t.q1(t.q1(b2))
        self.assertEqual(len(sq), 72)
        primitive = {}
        for (a, b, c), t0 in t.f.items():
            for i, k in ((x, y), (y, x)):
                for j, l in ((x, y), (y, x)):
                    put(primitive, (("b", a, zero), ("b", b, add(i, j)),
                                    ("c", c, add(k, l))), t0*(-1)**((i == y)+(j == y)))
        self.assertFalse(lin((1, sq), (F(5, 3), t.q0(primitive))))

    def test_su3(self):
        # Gell-Mann generators normalised by -2 tr. Check colours from the matrices.
        ts = []
        for a, b in combinations(range(3), 2):
            e = sp.zeros(3)
            e[a, b] = 1
            ts.extend([-sp.I*(e+e.T)/2, (e.T-e)/2])
        ts.extend([-sp.I*sp.diag(1, -1, 0)/2, -sp.I*sp.diag(1, 1, -2)/(2*sp.sqrt(3))])
        f = {}
        for a, A in enumerate(ts):
            for b, B in enumerate(ts):
                self.assertEqual(-2*sp.trace(A*B), int(a == b))
                for c, C in enumerate(ts):
                    coeff = -2*sp.trace((A*B-B*A)*C)
                    if coeff:
                        f[a, b, c] = coeff
        paired = [sp.diag(m, -m.T).todok() for m in ts]
        t, quarks = Twist(8, f), Twist(8, f, paired)
        b, s = gauge(t, "b", "b"), gauge(t, "c", "c", x, y)
        j1, j2 = [gauge(t, "b", "c", j=d) for d in (x, y)]
        self.assertEqual(t.q1(b), lin((3, diff(j1, y)), (-3, diff(j2, x))))
        self.assertEqual(t.q1(j1), lin((F(3, 2), diff(s, x))))
        k = matter({(i, i): 1 for i in range(6)})
        baryon = matter({(i, i): 1 if i < 3 else -1 for i in range(6)})
        self.assertEqual(quarks.q1(k), s)
        self.assertFalse(quarks.q1(baryon))
        self.assertFalse(quarks.q0(baryon))
        self.assertFalse(quarks.q1(quarks.q1(gauge(quarks, "b", "b", x, y))))
        # Finite colour tr b^4 = (tr b^2)^2/2. Test after applying the actual pair map.
        power2 = {}
        for a, A in enumerate(ts):
            for b0, B in enumerate(ts):
                power2[a, b0] = A*B
        fourth = {}
        for (a, b0), ab in power2.items():
            for (c, d), cd in power2.items():
                coeff = sum(ab[i, j]*cd[j, i] for (i, j) in ab.todok())
                if coeff:
                    put(fourth, tuple(("b", u, zero) for u in (a, b0, c, d)), coeff)
        self.assertEqual(fourth, lin((F(1, 8), mul(b, b))))
        self.assertEqual(t.q1(fourth), lin((F(1, 8), t.q1(mul(b, b)))))


if __name__ == "__main__":
    unittest.main(verbosity=2)
