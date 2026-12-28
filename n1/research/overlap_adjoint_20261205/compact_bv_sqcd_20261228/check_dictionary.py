"""Wick signs, gradient, two-arrow units and formal Koszul checks.

Run python3 -I -B -W error check_dictionary.py. No analytic inputs are tested.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path
import unittest

import sympy as sp

here = Path(__file__).resolve().parent
alg = run_path(str(here / "graded.py"))
Poly, variables = (alg[k] for k in ("Poly", "variables"))


def dot(a, b):
    return sum((v*w for v, w in zip(a, b, strict=True)), Poly())


class Dictionary(unittest.TestCase):
    def test_wick_table(self):
        c, b = variables(9, 9)
        f = {w: (-1)**sum(a > b for a, b in combinations(w, 2))
             for w in permutations(range(3))}

        def vertex(v):
            return sum((-F(t, 2)*b[3*v+i]*c[3*v+j]*c[3*v+k]
                        for (i, j, k), t in f.items()), Poly())

        def edge(y, v, w, hit="both"):
            o1 = sum((y.even(3*v+i).odd(3*w+i) for i in range(3)), Poly())
            o2 = sum((y.odd(3*v+i).even(3*w+i) for i in range(3)), Poly())
            return {"c": o1, "b": o2, "both": o1+o2}[hit]

        def wick(root, hit):
            terms = vertex(0)*vertex(1)*root
            return edge(edge(edge(terms, 1, 2, hit), 0, 2), 0, 1)

        bb, bc = dot(b[6:], b[6:]), dot(b[6:], c[6:])
        self.assertEqual(wick(bb, "b"), 4*(dot(c[:3], b[3:6])-dot(b[:3], c[3:6])))
        self.assertFalse(wick(bb, "c"))
        for hit in ("b", "c"):
            self.assertEqual(wick(bc, hit), 2*dot(c[:3], c[3:6]))
        # With distinct root colors the cc word need not vanish by itself.
        self.assertFalse(wick(c[6]*c[7], "both"))

    def test_two_arrows(self):
        g, ca, xf, xx, a, z, m, r = sp.symbols("g C rho_F rho_X a z m r", nonzero=True)
        area = sp.Rational(1, 2)
        pref = -1/(2*8*sp.pi**2)
        # Two derivatives on outputs, with one extra on the input of the bc row.
        wedge = area*sp.Rational(1, 4)
        l1 = pref*2*ca*g**2*wedge*2
        l2 = pref*ca*g**2*wedge*2
        self.assertEqual(l1, -ca*g**2/(32*sp.pi**2))
        self.assertEqual(l2, -ca*g**2/(64*sp.pi**2))
        h1, h2, s, t = sp.symbols("k1 k2 s t")
        e13 = (1-s)*(-h1/2) + t*(-h2/2)
        e23 = s*(-h1/2) + (1-t)*(-h2/2)
        self.assertEqual(sp.expand(-2*(e13+e23)), h1+h2)
        # Dictionary factors from b^2, b dc, dc dc to native raw-component sums.
        fields = (16*xf**2, 2*xf*xx, xx**2/4)
        q = -xx/xf
        native = [(q*fields[i]/fields[i+1]*l).expand() for i, l in enumerate((l1, l2))]
        self.assertEqual(native, [ca*g**2/(4*sp.pi**2), ca*g**2/(8*sp.pi**2)])
        # Independently use the two physical inputs of the signed bridge.
        p = sp.sqrt(a)*z
        a0, a1 = g**2/sp.pi**2, -2*a*r/3
        phys = [a0*p/(2*p), a1*m*2/(p*p)]
        read = {r: -3*g**2*z**2/(16*sp.pi**2*m)}
        for u, v in zip(native, phys):
            self.assertEqual(sp.simplify(u.subs(ca, 2) - v.subs(read)), 0)
        # Sign error on the second polarization breaks the letter criterion.
        self.assertEqual((phys[0]/(2*phys[1])).subs(read), 1)
        self.assertNotEqual((phys[0]/(-2*phys[1])).subs(read), 1)

    def test_all_descendant_types(self):
        # Homogeneous Koszul chains at fixed k-degree plus exterior degree.
        for size in range(13):
            basis = [(mask, i, size-mask.bit_count()-i)
                     for mask in range(4) for i in range(size-mask.bit_count()+1)]
            d, h = sp.zeros(len(basis)), sp.zeros(len(basis))
            for col, (mask, i, j) in enumerate(basis):
                for index, power in enumerate((i, j)):
                    sign = (-1)**(mask & ((1 << index)-1)).bit_count()
                    bit = 1 << index
                    if mask & bit:
                        row = (mask ^ bit, i+1-index, j+index)
                        d[basis.index(row), col] = sign
                    elif power:
                        row = (mask | bit, i-1+index, j-index)
                        h[basis.index(row), col] = sign*power
            self.assertTrue((d*d).is_zero_matrix)
            self.assertEqual(d*h+h*d, size*sp.eye(len(basis)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
