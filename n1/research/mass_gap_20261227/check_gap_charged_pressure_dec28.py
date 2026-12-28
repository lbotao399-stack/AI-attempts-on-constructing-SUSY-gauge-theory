#!/usr/bin/env python3
"""Finite checks of the open and charged pressure comparisons.

Run from the repository with Python 3 and NumPy. Exact checks use signed
quaternion units, integer grids and fractions. Matrix tests are numerical.
No size limit or probabilistic statement is inferred from this script.
"""
import math
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np


counts = Counter()
rng = np.random.default_rng(313452)


def check(name, ok):
    if not ok:
        raise ArithmeticError(name)
    counts[name] += 1


def close(name, a, b, tol=2e-11):
    check(name, np.allclose(a, b, atol=tol, rtol=tol))


def step(x, i, n):
    return x[:i] + ((x[i] + 1) % n,) + x[i + 1:]


def flat(n):
    return product(range(n), repeat=4)


def edges(n):
    return ((x, i) for x in flat(n) for i in range(4))


def faces(n):
    return ((x, i, j) for x in flat(n) for i in range(4) for j in range(i))


def qmul(a, b):
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return table[abs(a)-1][abs(b)-1] * (1 if a*b > 0 else -1)


def inv(a):
    return a if abs(a) == 1 else -a


def loop(link, n, x, i, j):
    return qmul(qmul(link[x, i], link[step(x, i, n), j]),
                inv(qmul(link[x, j], link[step(x, j, n), i])))


def boxes(b):
    # Noncommuting data make a tangential orientation error visible.
    random = Random(312 + b)
    n = 2*b
    sample = {(x, i): random.choice((1, 2, -2, 3, -3, 4))
              for x, i in edges(b) if x[i] < b - 1}

    def reflect(x):
        return tuple(min(t, 2*b-1-t) for t in x)

    tiling = {}
    for x, i in edges(n):
        a, z = reflect(x), reflect(step(x, i, n))
        tiling[x, i] = 1 if a == z else sample[a, i] if a[i] < z[i] else inv(sample[z, i])
    seen = Counter()
    for x, i, j in faces(n):
        value = loop(tiling, n, x, i, j)
        if x[i] % b == b-1 or x[j] % b == b-1:
            check("reflected crossing", value == 1)
        else:
            seen[value if abs(value) == 1 else abs(value)] += 1
    expected = Counter()
    for x, i, j in faces(b):
        if max(x[i], x[j]) < b-1:
            value = loop(sample, b, x, i, j)
            expected[value if abs(value) == 1 else abs(value)] += 16
    check("reflected internal", expected == seen)
    twist = {(x, i): 2+i if i < 2 and x[i] == n-1 else 1 for x, i in edges(n)}
    for x, i, j in faces(n):
        center = -1 if i == 1 and x[0] == x[1] == n-1 else 1
        check("central correction", center * loop(twist, n, x, i, j) == 1)


def offsets():
    for r, b in ((3, 9), (9, 27), (27, 54), (81, 243)):
        top = 1 << (r.bit_length()-1)
        for x in range(b-1):
            meetings = Counter()
            for offset in range(top):
                j, met = 1, False
                corners = []
                while j <= top:
                    a, z = (max(0, offset+j*((s-offset)//j)) for s in (x, x+1))
                    check("clamp", 0 <= a <= z < b and z-a <= j)
                    if met:
                        check("persistent meeting", a == z)
                    if a == z and not met:
                        meetings[j] += 1
                        met = True
                    for s, t in ((x, a), (x+1, z)):
                        corners.append((s//r - t//r, t//r*r))
                    j *= 2
                check("coarse joins", all(delta in (0, 1) and 0 <= v < b for delta, v in corners))
            check("meeting costs", all(j*k <= 2*top for j, k in meetings.items()))
            check("unmerged offsets", top-sum(meetings.values()) <= 1)


def holder():
    # Conditional Cauchy with a singular-sector law disjoint from the sea.
    for j in range(1, 35):
        w = [Fraction(1, 7), Fraction(2, 7), Fraction(4, 7)]
        clip = [Fraction(1, (j+1)**2), Fraction(j, j+1), Fraction(2, j+3)]
        mass = sum(w[::2])
        plus = sum(a*v for a, v in zip(w[::2], clip[::2]))
        minus = sum(a/v for a, v in zip(w, clip))
        check("conditional Cauchy", plus*minus >= mass**2)
        f = [clip[0], 0, 2*clip[2]]
        total = sum(a*v for a, v in zip(w, f))
        for p in range(2, 8):
            power = sum(a*(v/total)**p for a, v in zip(w, f))
            check("density tilt", 1 <= power <= (2/total)**p*sum(a*v**p for a, v in zip(w, clip)))


def qprod(*values):
    a = values[0]
    for b in values[1:]:
        a = np.r_[a[0]*b[0]-a[1:]@b[1:], a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]
    return a


def conj(q):
    return q*np.array([1., -1., -1., -1.])


def expq(x):
    t = np.linalg.norm(x)
    return np.r_[math.cos(t), np.sinc(t/math.pi)*x]


def logq(q):
    s = np.linalg.norm(q[1:])
    return q[1:]*(math.atan2(s, q[0])/s if s else 1.)


def rotation(q):
    return np.stack([qprod(q, u, conj(q))[1:] for u in np.eye(4)[1:]], axis=1)


def change():
    # Smooth input-dependent frames on four links. All tangent directions
    # are varied, including those changing the two frozen endpoint frames.
    inputs = np.stack([expq(.03*v) for v in rng.standard_normal((4, 3))])
    seed = np.stack([expq(v*g) for v, g in zip(rng.standard_normal((4, 3)), [1., .8, 1e-7, 1e-7])])

    def frames(u):
        return [qprod(u[i], conj(u[i-1])) for i in range(4)]

    frozen = [qprod(x, expq(v*1e-5)) for x, v in zip(frames(inputs), rng.standard_normal((2, 3)))]

    def image(u, t, inspect=False):
        g = frames(u)
        result = []
        for i, x in enumerate(u):
            a, b = g[i], g[(i+1) % len(g)]
            h = frozen[i] if i < 2 else a
            w = qprod(h, seed[i], conj(h))
            y = logq(qprod(conj(seed[i]), conj(a), w, x, b))
            z = qprod(a, seed[i], expq(t*y), conj(b))
            if inspect:
                close("frozen endpoint", z, qprod(w, x) if t == 1 else qprod(a, seed[i], conj(b)))
                close("adjoint multiply", rotation(qprod(a, seed[i])), rotation(a)@rotation(seed[i]))
            result.append(qprod(conj(w), z) if i < 2 else z)
        return np.array(result)

    for t in (0, 1):
        image(inputs, t, True)
    t, eps = 1-1e-7, 1e-6
    target = image(inputs, t)
    jac = []
    for direction in np.eye(12).reshape((12, 4, 3)):
        ends = []
        for s in (-eps, eps):
            y = np.array([qprod(expq(s*v), u) for v, u in zip(direction, inputs)])
            ends.append(np.concatenate([logq(qprod(z, conj(x))) for x, z in zip(target, image(y, t))]))
        jac.append((ends[1]-ends[0])/(2*eps))
    check("tangent", np.linalg.norm(np.array(jac)-np.eye(12), ord=np.inf) < 1e-4)
    check("Haar Jacobian", abs(np.linalg.det(jac)-1) < 1e-4)


def physical():
    x = np.array([[0., 1.], [1., 0.]])
    y = np.array([[0., -1j], [1j, 0.]])
    z = np.diag([1., -1.])
    gammas = [np.kron(y, a) for a in (x, y, z)] + [np.kron(x, np.eye(2))]
    chir = np.kron(z, np.eye(2))
    charge = -chir @ np.kron(np.eye(2), 1j*y)
    n = 2
    dim = 12*n**4
    identity = np.eye(dim)
    sites = {s: i for i, s in enumerate(flat(n))}
    grade = np.kron(np.eye(n**4), np.kron(chir, np.eye(3)))
    cmat = np.kron(np.eye(n**4), np.kron(charge, np.eye(3)))

    def kernel(link, bc):
        result = 3*identity.astype(complex)
        for s, i in edges(n):
            t = step(s, i, n)
            if bc == "box" and s[i] == n-1:
                continue
            spin = -1 if s[i] == n-1 and (bc == "A" or (bc == "T" and i == 3)) else 1
            hop = spin*np.kron((gammas[i]-np.eye(4))/2, rotation(link[s, i]))
            back = spin*np.kron((-gammas[i]-np.eye(4))/2, rotation(link[s, i]).T)
            a = slice(12*sites[s], 12*(sites[s]+1))
            b = slice(12*sites[t], 12*(sites[t]+1))
            result[a, b] += hop
            result[b, a] += back
        return grade @ result

    for bc in ("A", "P", "T", "box"):
        # Use identical local link fluctuations and the true wrap matrices.
        seed = {(s, i): np.eye(4)[1+i if bc == "P" and s[i] == n-1 and i < 2 else 0]
                for s, i in edges(n)}
        field = {e: qprod(v, expq(.0001*rng.standard_normal(3))) for e, v in seed.items()}
        H = kernel(field, bc)
        close("Wilson hermitian", H, H.conj().T)
        if bc == "box":
            for i in range(4):
                def reflect(s):
                    return s[:i]+(n-1-s[i],)+s[i+1:]
                copy = {(s, j): conj(field[step(reflect(s), j, n), j]) if i == j
                        else field[reflect(s), j] for s, j in edges(n)}
                perm = np.eye(n**4)[[sites[reflect(s)] for s in flat(n)]]
                rot = np.kron(perm, np.kron(chir@gammas[i], np.eye(3)))
                Hr = kernel(copy, bc)
                close("reflection sign", Hr, -rot @ H @ rot.conj().T)
                def poly(M):
                    b = M/16
                    a = identity - b@b
                    return (identity+grade@b@(identity+a/2+3*(a@a)/8))/2
                close("reflection clip", poly(Hr), rot@poly(H)@rot.conj().T)
            continue
        e0 = np.linalg.eigvalsh(kernel(seed, bc))
        check("seed Wilson floor", min(abs(e0)) >= 1-1e-12)
        w, v = np.linalg.eigh(H)
        check("Wilson gap", min(abs(w)) > 1/math.sqrt(2))
        D = (identity + grade@(v*np.sign(w))@v.conj().T)/2
        close("charge", (cmat@D).T, -cmat@D)
        close("GW", D@grade+grade@D, 2*D@grade@D)
        check("vacuum band", np.linalg.svd(D, compute_uv=False)[-1] > .05)
        sign, logdet = np.linalg.slogdet(D)
        close("det orientation", sign, 1)
        check("contraction", logdet < 1e-9)


def pf(a):
    if len(a) == 0:
        return 1.
    return sum((-1)**(i-1)*a[0, i]*pf(np.delete(np.delete(a, (0, i), 0), (0, i), 1))
               for i in range(1, len(a)))


def schur():
    # A small skew model with four slots absent at the origin, other low
    # slots, and complex perturbations. Test all deletion counts, including
    # those above the low dimension, at every point.
    d = .025
    j2 = np.array([[0., 1.], [-1., 0.]])
    for k in (0, 2, 4, 6, 8):
        for a in ((0, 4) if k >= 4 else (0,)):
            s = [0]*(a//2)+[.06]*((k-a)//2)+[.21, .61, .73, .97][k//2:]
            anchor = np.kron(np.diag(s), j2)
            perturb = rng.standard_normal((8, 8))
            perturb -= perturb.T.copy()
            perturb *= d/(4*np.linalg.norm(perturb, ord=2))
            for z in (0, .65, 1, 1j, -4j, 2+3j):
                A = anchor + z*perturb
                high = A[k:, k:]
                G = np.linalg.inv(high)
                S = A[:k, :k]-A[:k, k:]@G@A[k:, :k]
                lc, rc = np.eye(8, dtype=complex), np.eye(8, dtype=complex)
                lc[:k, k:], rc[k:, :k] = A[:k, k:]@G, G@A[k:, :k]
                mid = np.zeros_like(A)
                mid[:k, :k], mid[k:, k:] = S, high
                close("Schur", lc@mid@rc, A)
                sv = np.linalg.svd(A, compute_uv=False)[::-1]
                bound = (4/3)**(2*k)*abs(np.linalg.det(high))*(6*d)**k
                for j in range(9):
                    check("deletion", np.prod(sv[j:])*(3*d)**j <= bound*(1+1e-10))
                for u in (d/800, d, 3*d):
                    prod = np.prod(np.maximum(sv, u))
                    close("maximum", max(u**j*np.prod(sv[j:]) for j in range(9))/prod, 1)
                    check("clip", prod <= bound*(1+1e-10))
                for j in (0, 2, 4):
                    small = A[j:, j:]
                    close("Pfaffian", pf(small)**2, np.linalg.det(small))
                    check("minor", abs(pf(small))**2*(3*d)**j <= bound*(1+1e-10))
                if not z:
                    close("anchor", abs(pf(A[a:, a:])), math.prod(s[a//2:]))
                    if a == 4:
                        check("singular support", pf(A) == 0 and pf(A[4:, 4:]) > 0)


if __name__ == "__main__":
    for side in (2, 3):
        boxes(side)
    offsets()
    holder()
    change()
    physical()
    schur()
    print(f"PASS {sum(counts.values())} exact and numerical checks in {len(counts)} groups")
    print(dict(sorted(counts.items())))
