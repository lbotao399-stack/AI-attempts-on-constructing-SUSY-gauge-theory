"""Finite signs and charge tests for simple_trace.md, sections 5-7."""
from functools import cache
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import sympy as sp

alg = run_path(str(Path(__file__).with_name("graded.py")))
Poly = alg["Poly"]
one = alg["unit"](0)
x, _ = alg["variables"](8, 0)
zero = Poly()
indices = range(8)
block = sp.Matrix([[0, 1], [-1, 0]])
C = sp.diag(block, -block, block, -block)
I = sp.eye(8)
gamma = sp.diag(1, 1, -1, -1, 1, 1, -1, -1)


def row(a, i):
    return sum((x[j]*a[i, j] for j in indices), zero)


def neutral(p, m):
    return Poly((key, c) for key, c in p.items()
                if sum(gamma[i, i] for i in indices if key[0] >> i & 1) % m == 0)


def model(zeros):
    if zeros:
        # A chiral zero subspace of dimension four. The functional is an
        # *unnormalized* occupied coefficient even when its vacuum vanishes.
        d = (I-zeros*gamma)/2
        mask0 = sum(1 << i for i in indices if not d[i, i])
        def moment(mask):
            return int(mask == mask0)
    else:
        a = sp.zeros(8)
        for i, j, c in [(0, 2, 1), (0, 6, 3), (4, 2, 5), (4, 6, 2)]:
            for k in (0, 1):
                a[i+k, j+k] = c
        a -= a.T
        d = (I+a).inv()
        s = a*C.inv()
        assert s.T == -s
        @cache
        def moment(mask):
            if not mask:
                return sp.S.One
            i = (mask & -mask).bit_length()-1
            mask ^= 1 << i
            return sum(alg["sign"](mask, j)*s[i, j]*moment(mask ^ (1 << j))
                       for j in indices if mask >> j & 1)
    def value(p):
        return sum(c*moment(mask) for (mask, _), c in p.items())
    return d, value


class Trace(TestCase):
    def test_deletions(self):
        for zeros, m in ((0, 4), (0, 6), (0, 10), (0, 60), (1, 4), (-1, 4)):
            d, value = model(zeros)
            self.assertEqual((C*d).T, -C*d)
            self.assertEqual(d*gamma+gamma*d, 2*d*gamma*d)
            k = (I-d)*C.inv()
            dx = [row(d, i) for i in indices]
            def equation(i, p):
                return dx[i]*p-sum((p.odd(j)*k[i, j] for j in indices), zero)

            # Test the scaling operator including its internal contraction.
            y = -sum((equation(i, row(C.T, i)) for i in indices), zero)
            bare = sum((x[i]*row(C*d, i) for i in indices), zero)
            self.assertEqual(y, bare+one*(I-d).trace())
            self.assertEqual(value(y), 0)
            proj = neutral(y, m)
            for mask in range(256):
                p = Poly({(mask, ()): 1})
                self.assertEqual(value(p), value(neutral(p, m)))
                # Restrict to neutral spectators before dropping projection.
                if not neutral(p, m):
                    self.assertEqual(value(proj*p), 0)
                    continue
                replacements = sum(((x[i]-dx[i])*p.odd(i) for i in indices), zero)
                self.assertEqual(value(proj*p), value(replacements))
            pair = (x[0]*x[1]-x[2]*x[3])*(x[4]*x[5]-x[6]*x[7])
            p = neutral(pair, m)
            self.assertEqual(len(p), 4 if m == 4 else 2)
            self.assertNotEqual(value(p), 0)
            local, cross = zero, zero
            for i in indices:
                for j in indices:
                    v = p.odd(i).odd(j)*k[i, j]
                    if i//4 == j//4:
                        local += v
                    else:
                        cross += v
            self.assertEqual(value(local), 0)
            self.assertEqual(value(proj*pair), 4*value(p)-value(cross))
            if zeros:
                self.assertEqual(value(one), 0)
                self.assertEqual(value(cross), 0)
            else:
                self.assertNotEqual(value(cross), 0)
        print("Charge projections m=4,6,10,60 on two sites including both zero sectors")

    def test_integrated_coefficient(self):
        x0, c, c0, delta, b, t = sp.symbols("x c c0 delta B t", real=True)
        # Integrate a normalized value proportional to t^(-2) over [t,2t].
        scale = sp.integrate(2*x0/t, (t, t, 2*t))+(c+x0*c0)*t
        deriv = sp.integrate(-2*delta/(b*t), (t, t, 2*t))
        sol = sp.solve(sp.Poly(sp.expand_log(scale-deriv, force=True), t).all_coeffs(),
                       (c, x0), dict=True)
        self.assertEqual(sol, [{x0: -delta/b, c: c0*delta/b}])
        for d, want in ((2, sp.pi**2/3), (3, 4*sp.pi**2/27)):
            self.assertEqual(1/(6*d**2/(8*sp.pi**2)), want)

    def test_ratio(self):
        r, a, v, mass, m0 = sp.symbols("r a V mass m0", positive=True)
        b, beta = sp.symbols("B beta", positive=True)
        # Difference of means, including an arbitrary normalization m0.
        theta_a = 4*v*m0
        theta_p = 4*v*r*(m0-mass/a)
        ratio_prime = -beta*(theta_p-r*theta_a)/b
        e = -mass/a
        self.assertEqual(sp.simplify(ratio_prime+4*v*beta*e*r/b), 0)
        self.assertEqual(sp.simplify(-ratio_prime/(r*v)-4*beta*e/b), 0)
        self.assertEqual(ratio_prime.subs(r, 0), 0)


if __name__ == "__main__":
    main()
