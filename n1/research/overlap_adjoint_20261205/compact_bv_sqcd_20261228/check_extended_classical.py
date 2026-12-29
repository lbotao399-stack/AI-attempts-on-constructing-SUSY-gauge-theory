"""Classical N=4 interactions and the gauge-completed covariant square."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

root = Path(__file__).resolve().parent
x = run_path(str(root/"extended_abelian.py"))
gr = run_path(str(root/"graded.py"))
Poly = gr["Poly"]
one = gr["unit"](0)
gamma, C, G, P = (x[k] for k in ("gamma", "C", "G", "P"))
sig, upper, t, metric = (x[k] for k in ("lower", "upper", "two", "metric"))
rng = np.random.default_rng(327)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def vec(*terms):
    return [sum(col, Poly()) for col in zip(*terms, strict=True)]


def scale(c, a):
    if not isinstance(c, Poly):
        c = complex(c)
    return [c*y for y in a]


def cross(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in ((1, 2), (2, 0), (0, 1))]


def linear(v, b):
    return vec(*(scale(t0, y) for t0, y in zip(v, b, strict=True) if t0)) if any(v) else [Poly()]*3


def shadow(z, fields):
    """Check all generators at zero spacetime derivative with g=1."""
    h = gr["variables"](55, 0)[0]
    c, tau, psi = h[:3], h[3:7], [h[7+3*j:10+3*j] for j in range(16)]
    B = [scale(1, [int(v)*one for v in r]) for r in fields]
    V, M = x["closure"](z)
    T = z@sig
    ell = [linear(r, psi) for r in T]
    cov = [cross(B[a], B[b]) for a in range(10) for b in range(10)]
    spin = (t@z).reshape(100, 16).T/2
    hit = [linear(r, cov) for r in spin]
    sc = vec(scale(.5, cross(c, c)), linear(V[4:], B[4:]), linear(tau, ell[:4]),
             *(scale(-.5*(tau[i]*tau[j]), cov[i*10+j]) for i in range(4) for j in range(4)))
    sB = [vec(cross(c, b), e, linear(tau, [cross(a, b) for a in B[:4]]))
          for b, e in zip(B, ell, strict=True)]
    sP = [vec(cross(c, p), r, linear(tau, [cross(a, p) for a in B[:4]]))
          for p, r in zip(psi, hit, strict=True)]
    sE = [linear(r, sP) for r in T]
    sF = [vec(cross(sB[a], B[b]), cross(B[a], sB[b]))
          for a in range(10) for b in range(10)]
    sq_c = vec(cross(sc, c), linear(V[4:], sB[4:]), linear(V[:4], ell[:4]),
               scale(-1, linear(tau, sE[:4])),
               *(scale(-.5*(V[i]*tau[j]-V[j]*tau[i]), cov[10*i+j])
                 for i in range(4) for j in range(4)),
               *(scale(-.5*(tau[i]*tau[j]), sF[10*i+j])
                 for i in range(4) for j in range(4)))

    def sq(b, sb, shift):
        return vec(cross(sc, b), scale(-1, cross(c, sb)), shift,
                   linear(V[:4], [cross(a, b) for a in B[:4]]),
                   *(scale(-u, vec(cross(d, b), cross(a, sb)))
                     for u, d, a in zip(tau, sB[:4], B[:4], strict=True)))

    sq_B = [sq(b, sb, e) for b, sb, e in zip(B, sB, sE, strict=True)]
    sq_P = [sq(p, sp, linear(r, sF)) for p, sp, r in zip(psi, sP, spin, strict=True)]
    E = [vec(*(linear(upper[j, i], [cross(B[j], p) for p in psi])
               for j in range(10))) for i in range(16)]
    corrected = [vec(sq_P[i], linear(M[i], E)) for i in range(16)]
    return sq_c, sq_B, sq_P, corrected


class Classical(TestCase):
    def test_gauge_ghost(self):
        for seed in range(3):
            B = rng.integers(-2, 3, (10, 3))
            z = rng.integers(-2, 3, 16)
            if seed == 1:
                z[8:] = 0
            if seed == 2:
                z[4:] = 0
            c, b, p, zero = shadow(z, B)
            self.assertFalse(any(c))
            self.assertFalse(any(sum(b, [])))
            self.assertFalse(any(sum(zero, [])))
            self.assertTrue(any(sum(p, [])))
            print("gauge, boson, corrected squares zero. Uncorrected spin terms",
                  sum(map(len, sum(p, []))))

    def test_interaction(self):
        for _ in range(10):
            phi = rng.integers(-3, 4, (3, 3))+1j*rng.integers(-3, 4, (3, 3))
            X = x["scalar_columns"](phi)
            F = np.cross(X[:, None], X[None, :])
            square = np.einsum("abx,cdx,ac,bd->", F, F, metric[4:, 4:], metric[4:, 4:])/4
            v = np.sum(np.cross(phi, phi.conj()), axis=0)
            grad = [np.cross(phi[(i+1) % 3], phi[(i+2) % 3]) for i in range(3)]
            close(square, np.vdot(v, v)/2+2*sum(np.vdot(a, a) for a in grad))
            q = np.einsum("abij,abc->ijc", t[4:, 4:], F)/2
            close(q[:4, :4], G[:, :, None]*v)
            mass = np.einsum("aij,ax->ijx", upper[4:], X)
            for i in range(3):
                ix = slice(4+4*i, 8+4*i)
                jx = slice(4+4*((i+1) % 3), 8+4*((i+1) % 3))
                kx = slice(4+4*((i+2) % 3), 8+4*((i+2) % 3))
                close(q[ix, :4], -2*(P[0][:, :, None]*grad[i].conj()
                                       +P[1][:, :, None]*grad[i]))
                for block, u in ((mass[:4, ix], phi[i].conj()), (mass[jx, kx], phi[i])):
                    goal = (-1j*np.sqrt(2)*(C@P[0])[:, :, None]*u
                            +1j*np.sqrt(2)*(C@P[1])[:, :, None]*u.conj())
                    close(block, goal)


if __name__ == "__main__":
    main()
