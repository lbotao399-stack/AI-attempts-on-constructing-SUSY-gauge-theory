"""One-extra-spinor pushforward, reversal contact and Schur derivatives."""
from functools import cache
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm, expm_frechet

root = Path(__file__).resolve().parent
lift = run_path(str(root/"heat_lift.py"))
action = run_path(str(root/"check_heat_action.py"))
op = action["op"]
C, G, S = op["C"], op["CHI"], op["C"]@op["GAMMA"][3].real
J = -C@G
gr = lift["graded"]
Poly, unit = gr["Poly"], gr["unit"](0)
z = gr["variables"](12, 0)[0]
xi, eta, chi = z[:4], z[4:8], z[8:]
close, pf = action["close"], action["pf"]


def one_term(mask):
    return Poly({(mask, ()): 1})


def compare(a, b):
    close([abs(t) for t in (a-b).values()], 0)


def reflection_images():
    args = [x+1j*y for x, y in zip(xi, eta, strict=True)]+eta+chi
    return [sum((int(round(s))*args[i-i % 4+j] for j, s in enumerate(S[i % 4])),
                Poly()) for i in range(12)]


images = reflection_images()


@cache
def reverse_term(mask):
    if mask == 0:
        return unit
    k = mask.bit_length()-1
    return images[k]*reverse_term(mask ^ 1 << k)


def reverse(word, contact=True):
    if contact:
        for j in (0, 2):
            word = word+word.odd(j).odd(j+1)
    return sum((complex(c).conjugate()*reverse_term(m) for (m, _), c in word.items()),
               Poly())


def moments(matrix):
    n = len(matrix)

    @cache
    def body(m):
        if not m:
            return 1.
        if m.bit_count() % 2:
            return 0.
        i = (m & -m).bit_length()-1
        rest = m ^ (1 << i)
        return sum(gr["sign"](rest, j)*matrix[i, j]*body(rest ^ (1 << j))
                   for j in range(i+1, n) if rest & (1 << j))

    def integrated(word, shift=0):
        total = (1 << n)-1
        return sum(v*gr["wedge_sign"](m >> shift, total ^ (m >> shift))
                   *body(total ^ (m >> shift)) for (m, _), v in word.items())
    return integrated


def random_generator(rng, j):
    k = action["quaternionic"](rng, j)
    return k-np.eye(len(k))*np.trace(k)/len(k)


class ExtraSpinor(TestCase):
    def test_all_insertions(self):
        rng = np.random.default_rng(921)
        K = 0.37*random_generator(rng, J)
        M = .37*op["C"]+.246j*(op["CP"]-op["CM"])
        X = lift["kinetic"](K, J, G)
        # xi, eta, chi for the full polynomial. eta, chi for the image.
        Y = np.block([[X[4:, 4:], X[4:, :4]], [X[:4, 4:], X[:4, :4]]])
        m = np.tile(M, (2, 2))
        Y = block_diag(Y, -C)
        Y[4:, 4:] += m
        h = action["heat"]["from_hermitian"](K, G, 1.)
        physical = block_diag(C@h.D, -C)+m
        big, small = moments(Y), moments(physical)

        @cache
        def reduce_term(mask):
            return lift["reduce_word"](one_term(mask), J, G, M)

        def reduce(word):
            return sum((v*reduce_term(m) for (m, _), v in word.items()), Poly())

        wrong = 0
        for mask in range(1 << 12):
            w = one_term(mask)
            a = reduce(w)
            self.assertTrue(all(not m & 15 for m, _ in a))
            close(big(w), np.exp(h.log_heavy)*small(a, 4))
            b = reverse(w)
            compare(w, reverse(b))
            compare(reverse(a), reduce(b))
            if max(map(abs, (reverse(a)-reduce(reverse(w, False))).values()),
                   default=0) > 1e-10:
                wrong += 1
        self.assertGreater(wrong, 100)
        print("4096 insertions and reversals, failures without pair contact", wrong)

    def test_schur_derivatives(self):
        rng = np.random.default_rng(7521)
        for dim in (1, 2, 4):
            j, g, c = (np.kron(a, np.eye(dim)) for a in (J, G, C))
            K = .29*random_generator(rng, j)
            dK = random_generator(rng, j)
            heat = action["heat"]["from_hermitian"]
            f = heat(K, g, 1.)
            n = len(K)
            X = lift["kinetic"](K, j, g)
            close(X+X.T, 0)
            U = X[n:, n:]
            close(pf(U), np.exp(f.log_heavy))
            V = np.linalg.inv(U)
            close(X[:n, :n]-X[:n, n:]@V@X[n:, :n], c@f.D)
            dU = j@expm_frechet(2*K, 2*dK, compute_expm=False)
            dA = X[:n, n:]@V@dU@V@X[n:, :n]
            t = 1.2e-5
            left, right = heat(K-t*dK, g, 1.), heat(K+t*dK, g, 1.)
            close(dA, c@(right.D-left.D)/(2*t), 1e-8)
            close(np.trace(V@dU)/2, (right.log_heavy-left.log_heavy)/(2*t), 1e-8)
            close(np.trace(V@dU)/2, np.trace(f.sign@dK)/2)

    def test_conditional_covariance(self):
        rng = np.random.default_rng(7432)
        for _ in range(8):
            K = .4*random_generator(rng, J)
            B = np.linalg.inv(np.eye(4)+expm(2*K))
            Kref = -S@K.conjugate()@S.T
            Bref = np.linalg.inv(np.eye(4)+expm(2*Kref))
            close((-1j*Bref).conjugate()@S, S@(-1j*B+1j*np.eye(4)))
            close((Bref@J).conjugate(), -S@B@J@S.T+J)


if __name__ == "__main__":
    main()
