"""A mixed R and spinor-row calculation with both elimination orders."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

d = run_path(str(Path(__file__).with_name("check_summed_density.py")))
Ds, C, G, I = [d[k] for k in ["Ds", "C", "G", "I"]]
add, dot, mv, pi = [d[k] for k in ["add", "dot", "mv", "pi"]]
action, transform = d["action"], d["transform"]
unit = d["unit"]
N = 12
q, dual = d["variables"](13, N)
eta, L, ell, omega = q[:4], q[4:8], q[8:12], q[12]
varpi, theta, ell_star = dual[:4], dual[4:8], dual[8:]
one = unit(N)


def delta(x, full=False):
    return -add(x.even(i).odd(i) for i in range(0 if full else 4, N))


def zero_varpi(x):
    return d["Poly"]({k: v for k, v in x.items() if not any(k[1][:4])})


# Independent dual-transforming source row. omega has no variation.
Hf = -dot(theta, [omega*p for p in mv(G, L)])+dot(ell_star, [omega*p for p in mv(G, ell)])
rigid = dot(ell, L)
contact = F(1, 2)*dot(ell, mv(C, ell))
shift = mv(C, ell)


def rot(x):
    return add(omega*int(G[i, i])*(L[i]*x.odd(4+i)-ell[i]*x.odd(8+i))
               for i in range(4))


def translate(f):
    return transform(q, [a+b for a, b in zip(L, shift)], f)


class SummedBV(TestCase):
    def test_source_push(self):
        self.assertFalse(rot(rigid))
        self.assertTrue(rot(contact))
        for D in Ds:
            nu = F(np.trace(G@(I-D)))
            W = action(D, eta, L).exp(N, 4)
            B = pi(W)
            self.assertFalse(rot(B)+nu*omega*B)
            source = W*dot(ell, eta).exp(N, 4)
            # Keep the flavor lift of the integrated-out coordinate until Delta acts.
            row = mv(G, [x-y for x, y in zip(L, mv(D, eta))])
            aux = -dot(varpi, [omega*x for x in row])
            big = source*(one+Hf+aux)
            ans = zero_varpi(pi(big))
            T = (rigid+contact).exp(N, 4)
            self.assertFalse(ans-T*translate(B)*(one+Hf))
            self.assertFalse(zero_varpi(pi(delta(big, full=True)))-delta(ans))
            # There is a separate contraction of the eliminated antifield.
            self.assertTrue(delta(W*aux, full=True))
            self.assertFalse(pi(delta(W*aux, full=True)))
            sigma = rigid.exp(N, 4)*B*(one+Hf)
            self.assertFalse(delta(sigma)+nu*omega*sigma)

    def test_mixed_contact(self):
        for D in Ds:
            nu = F(np.trace(G@(I-D)))
            B = pi(action(D, eta, L).exp(N, 4))
            translated = translate(B)
            prefactor = (rigid+contact).exp(N, 4)
            raw = prefactor*translated
            diff = rot(raw)+nu*omega*raw
            derivative = -2*add(omega*int(G[i, i])*shift[i]*translate(B.odd(i+4))
                                for i in range(4))
            self.assertFalse(diff-prefactor*(rot(contact)*translated+derivative))
            self.assertTrue(diff)
            if np.any(D):
                self.assertTrue(derivative)


if __name__ == "__main__":
    main()
