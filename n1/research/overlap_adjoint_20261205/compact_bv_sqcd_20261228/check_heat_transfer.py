"""Direct exterior products and the time-row transfer in heat_transfer.md."""
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

slab = run_path(str(Path(__file__).with_name("check_heat_positive.py")))
ops = slab["ops"]
g4, G = ops["GAMMA"][3].real, ops["CHI"]
R = g4@G


def annihilation(i):
    a = np.zeros((16, 16))
    for x in range(16):
        if x & 1 << i:
            a[x ^ 1 << i, x] = (-1)**((x & ((1 << i)-1)).bit_count())
    return a


a = np.array([annihilation(i) for i in range(4)])
v = np.vstack([np.eye(2), -np.eye(2)])/np.sqrt(2)
u = 0.087
E = np.einsum("st,sij->tij", v, a)
E = np.concatenate((E, E.transpose(0, 2, 1)))*np.sqrt(u)
F = np.einsum("st,sij->tij", R@v, a)
F = np.concatenate((-F.transpose(0, 2, 1), F))*np.sqrt(u)
A = 3*u*np.array([(x & 3).bit_count()-(x >> 2).bit_count() for x in range(16)])
bottom = np.zeros(16)
bottom[[0, 3, 12, 15]] = 1


def bra(M):
    return ((np.eye(16)+M*a[0].T@a[1].T)
            @(np.eye(16)-np.conj(M)*a[2]@a[3]))[3]


def kernel(alpha, beta, m, seam_sign=True):
    x = bottom.copy()
    p = 1.
    letters = [(t, 0, k) for t, k in alpha]+[(t, 1, k) for t, k in beta]
    for t, j, k in sorted(letters, reverse=True):
        x = (E if j == 0 else F)[k]@(np.exp(A*(p-t))*x)
        p = t
    c = sum(t > s for t, _ in alpha for s, _ in beta)
    exponent = c+len(beta)*(len(beta)-1)//2
    z = bra(m)@(np.exp(A*p)*x)
    return (-1)**exponent*z if seam_sign else z


def row(value, i, op, odd=True):
    x = value.reshape(16**i, 16, -1)
    if odd:
        sign = np.array([(-1)**k.bit_count() for k in range(16**i)])
        x = x*sign[:, None, None]
    return np.einsum("jk,akb->ajb", op, x).ravel()


def tensors(items):
    out = np.array([1.])
    for v0 in items:
        out = np.kron(out, v0)
    return out


def direct(strings, masses):
    n = len(strings)
    events = [(t, b, k) for b, arr in enumerate(strings) for t, k in arr]
    h = sum(A.reshape((1,)*i+(16,)+(1,)*(n-1-i)) for i in range(n)).ravel()
    x = tensors([bottom]*n)
    p = 1.
    for t, b, k in sorted(events, reverse=True):
        x = np.exp(h*(p-t))*x
        # Whole-bond word, with the operator on the right acting first.
        x = row(x, (b+1) % n, E[k])
        x = row(x, b, F[k])
        if b == n-1:
            x = -x
        p = t
    return tensors([bra(m) for m in masses])@(np.exp(h*p)*x)


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=1e-10, atol=1e-14)


class Transfer(TestCase):
    def test_event_orders(self):
        rng = np.random.default_rng(8315)
        nonzero = wrong = 0
        for n in (2, 3):
            masses = 0.15*(rng.normal(size=n)+1j*rng.normal(size=n))
            for rep in range(95):
                strings = []
                for j in range(n):
                    length = (rep % 2)+2*rng.integers(2)
                    strings.append(sorted((rng.random(), rng.integers(4)) for _ in range(length)))
                val = direct(strings, masses)
                prod = 1.
                for j in range(n):
                    X, Y = strings[j-1], strings[j]
                    z = kernel(X, Y, masses[j])
                    close(z, kernel(Y, X, masses[j]).conjugate())
                    prod *= z
                close(val, prod)
                if abs(val) > 1e-12:
                    nonzero += 1
                    unsigned = np.prod([kernel(strings[j-1], strings[j], masses[j], False)
                                        for j in range(n)])
                    wrong += abs(val-unsigned) > 1e-12
        self.assertGreater(nonzero, 15)
        self.assertGreater(wrong, 2)
        print("nonzero strings", nonzero, "changed by sorting", wrong)

    def test_all_three_event_words(self):
        # Two rows, scalar mass held fixed. The data at both ends are
        # identified. Check the small order coefficients of the time-ordered
        # product directly for every channel choice, including the AP sign.
        times = (0.037, 0.42, 0.87)
        masses = (0.2+0.51j, -0.93+0.8j)
        for K in (1, 2, 3):
            for choice in product(range(8), repeat=K):
                a0 = [[], []]
                for t, i in zip(times[:K], choice, strict=True):
                    a0[i//4].append((t, i % 4))
                x, y = a0
                z = kernel(y, x, masses[0])*kernel(x, y, masses[1])
                close(z, direct(a0, masses))

    def test_size_monotonicity(self):
        u0, t, m, y, q = (0.13, 0.7, 0.5j, 0.9, 1)
        def free(n):
            z, g, w, _ = slab["blocks"](n, u0, t, np.eye(1))
            return (z*w*np.linalg.det(np.eye(2*n)+g*np.tile([m, m.conjugate()], n))).real
        pressure = np.array([np.log(free(n))/n for n in (2, 4, 6, 8, 12, 16, 24, 32)])
        self.assertLess(np.max(np.diff(pressure)), 2e-12)
        chiral = slab["chiral"]
        vals = np.array([chiral(n, u0, t, m, y, q, np.eye(1)).real for n in (2, 4, 6)])
        self.assertTrue(np.all(np.diff(np.log(vals)/[2, 4, 6]) < 0))
        self.assertGreater(vals[0]*vals[2], vals[1]**2)
        print("free and interacting pressures", pressure, np.log(vals)/[2, 4, 6])


if __name__ == "__main__":
    main()
