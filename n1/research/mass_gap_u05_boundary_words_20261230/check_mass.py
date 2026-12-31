"""Exhaustive small Pfaffian checks, including rank loss and exact zero modes."""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from functools import cache
from itertools import combinations
import numpy as np
from scipy.linalg import fractional_matrix_power

N = 8
I = np.eye(N)
G = np.diag([1, 1, -1, -1]*2)
J = np.kron(np.eye(N//2), [[0., 1.], [-1., 0.]])
C = -J @ G
WORDS = [w for k in range(N+1) for w in combinations(range(N), k)]
WORDS += [(0, 2, 0, 5), (3, 2, 0, 7), (3, 1), tuple(range(N)) + (1, 3)]


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def close(x, y, reason, atol=1e-10):
    require(np.max(np.abs(x-y)) < atol, reason)


def reader(a):
    close(a, -a.T, "skew")

    @cache
    def pf(ids):
        if not ids:
            return 1.
        return sum((-1)**(j-1)*a[ids[0], ids[j]]*pf(ids[1:j]+ids[j+1:])
                   for j in range(1, len(ids)))

    def get(w):
        if len(w) > N or len(set(w)) != len(w):
            return 0.
        sign = sum(i-j for j, i in enumerate(w))
        sign += sum(x > y for j, x in enumerate(w) for y in w[j+1:])
        return (-1)**sign * pf(tuple(j for j in range(N) if j not in w))

    close(get(())**2, np.linalg.det(a), "Pfaffian square")
    return get


def minors(a, t, w):
    if len(w) > N:
        return 0.
    rows = t[list(w)]
    return sum(np.linalg.det(rows[:, idx])*a(idx) for idx in combinations(range(N), len(w)))


def frame_check(d, ref):
    def kernel(s):
        return d + s*(I-d)

    m = kernel(ref)
    t = fractional_matrix_power(m, -.5)
    vac = reader(C @ m)(())
    close(t.T @ C @ m @ t, C, "charge congruence")
    close(np.linalg.det(t)*vac, 1., "oriented normalization")
    require(np.linalg.norm(t, 2) <= ref**(-.5)+1e-11, "frame cost")
    steps = [0., .21*ref, .211*ref, ref]
    prev, count = None, 0
    for s in steps:
        a = C @ kernel(s)
        g = t.T @ a @ t
        require(np.linalg.norm(g, 2) <= 1+1e-11, "segment contraction")
        v, r = reader(a), reader(g)
        for w in WORDS:
            scale = ref**(-.5*len(w))
            close(v(w), vac*minors(r, t, w), ("all-rank source", w))
            require(abs(v(w)) <= abs(vac)*scale+1e-10, "size")
            if prev is not None:
                l = max(0, N-len(w))//2
                require(abs(v(w)-prev(w)) <=
                        abs(vac)*scale*l*abs(s-old)/ref+1e-10, "variation")
            count += 1
        prev, old = v, s
    return count


def qr_check(rng):
    count = 0

    def rand():
        return rng.normal(size=(N, N)) + 1j*rng.normal(size=(N, N))

    def skew():
        m = rand()
        m = m-m.T
        return m/np.linalg.norm(m, 2)

    for rank in (0, 1, 2, 4, N):
        a = skew()
        b = .97*a+.03*skew()
        t = rand()[:, :rank] @ rand()[:rank, :]/N
        v, r = reader(a), reader(b)
        for k in range(N+1):
            w = tuple(range(k))
            rows = t[:k]
            q, _ = np.linalg.qr(rows.conj().T, mode="complete")
            u = rows @ q
            close(np.linalg.norm(u[:, k:]), 0., "QR tail")
            h = np.linalg.det(u[:, :k])
            x, y = minors(v, t, w), minors(r, t, w)
            close(np.linalg.det(q)*x, h*reader(q.T @ a @ q)(w), "QR identity")
            cost = np.linalg.norm(t, 2)**k
            require(abs(x) <= cost + 1e-10, "rows")
            require(abs(x-y) <= cost*((N-k)//2)*np.linalg.norm(a-b, 2)+1e-10, "rows lip")
            count += 1
    return count


def run():
    rng = np.random.default_rng(181010)
    h = rng.normal(size=(N, N)) + 1j*rng.normal(size=(N, N))
    h += h.conj().T
    h = (h-J @ h.conj() @ J)/2
    _, q = np.linalg.eigh(h)
    # Sign involutions with equal and unequal chiral ranks, plus exact
    # endpoint cases. They exercise the algebra, not the gauge distribution.
    signs = [q @ np.diag([1]*j+[-1]*(N-j)) @ q.conj().T for j in (2, 4, 6)]
    signs += [I, -I, G, -G]
    count, singular = 0, 0
    for s in signs:
        d = (I+G @ s)/2
        close(d.conj().T @ d, (d+d.conj().T)/2, "overlap circle")
        if abs(reader(C @ d)(())) < 1e-12:
            singular += 1
        for m in (.09, .76, 1.):
            count += frame_check(d, m)
    require(singular >= 5, "untested zero modes")
    require(reader(np.zeros((N, N)))(tuple(range(N))) == 1., "saturated source")
    print(f"PASS {count} source checks, {singular} singular matrices, {qr_check(rng)} QR cases")


if __name__ == "__main__":
    run()
