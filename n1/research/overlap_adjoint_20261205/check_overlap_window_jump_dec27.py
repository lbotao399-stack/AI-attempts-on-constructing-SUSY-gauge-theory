"""Sharp charged crossings, issue 305, adjoint overlap D01.2.

Finite algebra and inequalities only. The fitting, integration estimates
and cutoff selections use the written proofs. The circle matrices below
need no spatial locality for the identities, and test the discarded term too.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
"""
from collections import Counter
from pathlib import Path
import hashlib
import re

import numpy as np


rng = np.random.default_rng(20261227)
counts = Counter()
eps = 1.0e-8


def test(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1


def equal(name, a, b):
    test(name, np.allclose(a, b, atol=eps, rtol=eps))


def le(name, a, b):
    test(name, a <= b + eps * (1 + abs(b)))


def op(a):
    return np.linalg.norm(a, 2)


def hs(a):
    return np.linalg.norm(a.ravel())


def nuclear(a):
    return np.linalg.svd(a, compute_uv=False).sum()


def complex_array(m, n):
    return rng.normal(size=(m, n)) + 1j*rng.normal(size=(m, n))


def partner(n):
    return np.kron(np.eye(n), [[0., 1.], [-1., 0.]])


def frame(n):
    # Orthonormalize one column per pair, with its canonical partner.
    cols = []
    j = partner(n)
    for _ in range(n):
        x = complex_array(2*n, 1).ravel()
        for v in cols:
            x -= np.vdot(v, x)*v
        x /= hs(x)
        cols.extend((x, -j@x.conj()))
    y = np.column_stack(cols)
    equal("frame", y.conj().T@y, np.eye(2*n))
    equal("partner", j@y.conj(), y@j)
    return y


def phases(z):
    return np.divide(z.conj(), np.abs(z), out=np.zeros_like(z), where=np.abs(z) > 0)


def lipschitz(f):
    return max(abs(f[i]-f[j]) / abs(i-j)
               for i in range(len(f)) for j in range(i))


def nuclear_step(k, q, a, n):
    # A line of sites with both chiralities. Keep the exact omitted commutator.
    v = np.eye(4*n) + k
    d = np.linalg.inv(v)
    pos = np.tile(np.repeat(np.arange(n), 2), 2)
    p = np.diag((pos < 2).astype(float))
    r = np.diag((pos >= n-2).astype(float))
    gap = n - 3
    dist = np.maximum(pos-1., 0.)
    phi = np.diag(np.clip(2.-4.*dist/gap, 0., 1.))
    j = np.diag(((dist >= gap/8) & (pos <= n-2-gap/8)).astype(float))
    comm = d@phi - phi@d
    error = comm - j@comm@j
    crossing = p@k@r
    equal("inverse identity", crossing, p@v@comm@v@r)
    first, last = p@v@j, j@v@r
    equal("middle plus error", crossing, first@comm@last + p@v@error@v@r)
    y = (q * abs(pos[:, None]-pos[None, :]) * abs(k))**2
    yp, yr = np.trace(p@y@np.ones_like(y)), np.trace(r@y@np.ones_like(y))
    le("left restriction", q*hs(first), 8*np.sqrt(yp)/gap)
    le("right restriction", q*hs(last), 8*np.sqrt(yr)/gap)
    le("nuclear bound", (q*q/a)*nuclear(crossing),
       64*np.sqrt(yp*yr)*op(comm)/(gap**2*a) + (q*q/a)*op(error)*hs(v)**2)
    return y.sum()


def ordered(x, z, profile):
    first = x[::2, ::2]*z[1::2, 1::2]
    second = x[::2, 1::2]*z[1::2, ::2]
    return np.sum(profile*(first-second))


def one_line(blocks, h, q, a, heights, n):
    # Two independent moving row maps with repeated physical sites.
    l = rng.normal(size=(3, 2))
    r = rng.normal(size=(4, 2))
    l /= op(l)
    r /= op(r)
    left = np.kron(l, np.eye(2))
    right = np.kron(r, np.eye(2))
    x = np.array([left@z[:4, -4:]@right.T for z in blocks])
    full = x.sum(axis=0)
    u, v = complex_array(3, 5), complex_array(4, 5)
    u /= np.linalg.norm(u, axis=1)[:, None]
    v /= np.linalg.norm(v, axis=1)[:, None]
    weight = u@v.conj().T
    for swap in [False, True]:
        vals = np.array([ordered(full, z, weight) if swap else ordered(z, full, weight)
                         for z in x])
        alpha = phases(vals)
        weighted = np.einsum('i,ijk->jk', alpha*heights/a, x)
        le("operator bound", op(weighted), q/a)
        le("Hilbert multiplier", op(weight*weighted[::2, ::2]),
           op(weighted[::2, ::2]))
        equal("absolute choice", np.dot(abs(vals), heights/a),
              ordered(full, weighted, weight) if swap else ordered(weighted, full, weight))
        le("weighted variation", abs(vals)@(heights/a), 2*q/a*nuclear(full))
        le("envelope", nuclear(full), q*nuclear(h[:4, -4:]))
        for m in heights/a:
            for high in [heights/a > m, heights/a >= m]:
                le("high including endpoints", abs(vals[high]).sum(),
                   2*q/(a*m)*nuclear(full))
        jump_test(x, vals, weight, full, swap, heights/a, n)


def jump_test(blocks, vals, profile, full, swap, heights, n):
    # Exact integral of each signed error on a cell for a log-linear taper.
    z = np.log(heights)
    w = np.log(2.)
    grid = np.unique(np.r_[z, z-w, np.linspace(z.min()-w, z.max(), 5*n)])
    weights = np.zeros_like(z, dtype=complex)
    cost = 0.
    for x, y in zip(grid, grid[1:]):
        # There is no interior breakpoint. Midpoint integration is exact.
        v = z - (x+y)/2
        diff = (v <= 0) - np.clip(1-v/w, 0., 1.)
        signed = (y-x)*diff
        value = signed@vals
        weights += phases(np.array([value]))[0]*signed
        cost += abs(value)
    equal("jump duality", weights@vals, cost)
    le("jump uniform", max(abs(weights)), w)
    for i in range(len(z)):
        for j in range(i):
            le("jump Lipschitz", abs(weights[i]-weights[j]), 2*abs(z[i]-z[j]))
    comb = np.einsum('i,ijk->jk', weights, blocks)
    equal("jump integral", ordered(full, comb, profile) if swap else
          ordered(comb, full, profile), cost)


def sharp_pairs(coeff, heights, f, g, y):
    logdiff = np.log(heights[:, None]/heights[None, :])
    bound = .5*lipschitz(f)*lipschitz(g)*y
    le("log squared", (logdiff**2*abs(coeff)).sum(), bound)
    steps = np.log(heights)
    grid = np.unique(steps)
    area = 0.
    for a, b in zip(grid, grid[1:]):
        for c, d in zip(grid, grid[1:]):
            if c < a:
                continue
            val = coeff[np.ix_(steps <= a, steps >= d)].sum()
            area += abs(val)*(b-a)*(d-c)*(.5 if a == c else 1)
    le("two threshold area", area, .5*bound)
    for b in heights:
        for big in heights[heights > b]:
            for l in [heights < b, heights <= b]:
                for r in [heights < big, heights <= big]:
                    ll = coeff[np.ix_(l, r)].sum()
                    lh = coeff[np.ix_(l, ~r)].sum()
                    hl = coeff[np.ix_(~l, r)].sum()
                    hh = coeff[np.ix_(~l, ~r)].sum()
                    equal("low polarization", ll+lh, coeff[l].sum())
                    equal("partition", ll+lh+hl+hh, coeff.sum())
                    le("separated jump", abs(lh)*np.log(big/b)**2, bound)


def experiment(n):
    a, q = .03, .008
    u, v = frame(n), frame(n)
    h = np.sort(np.r_[rng.uniform(.0003, .8, n-3), [.019, .019, 1.]])
    heights = np.unique(h)
    t = np.sqrt(1-h*h)/h
    tvec = np.repeat(t, 2)
    total = (u*tvec)@v.conj().T
    zeros = np.zeros_like(total)
    k = np.block([[zeros, total], [-total.conj().T, zeros]])
    y = nuclear_step(k, q, a, n)
    d = np.linalg.inv(np.eye(4*n)+k)
    equal("circle", d+d.conj().T, 2*d.conj().T@d)
    equal("height", np.linalg.svd(d, compute_uv=False), np.repeat(h[::-1], 4))
    cinv = np.kron(np.diag([1., -1.]), partner(n))
    centered = q*(np.linalg.inv(np.linalg.inv(cinv)@d) - cinv)
    equal("centered covariance", centered, q*k@cinv)
    for sigma in (1, -1):
        x, z = (u, v) if sigma == 1 else (v, -u)
        raw = (x*tvec)@z.conj().T
        parts = np.array([(x*(tvec*np.repeat(h == c, 2)))@z.conj().T for c in heights])
        blocks = q*parts@(-sigma*partner(n))
        block = centered[:2*n, 2*n:] if sigma == 1 else centered[2*n:, :2*n]
        equal("signed covariance block", blocks.sum(axis=0), block)
        equal("complete bands", parts.sum(axis=0), raw)
        one_line(blocks, raw, q, a, heights, n)
        for _ in range(3):
            f, g = complex_array(2, n)
            f[2:], g[:-2] = 0, 0
            profile = f[:, None]*g[None, :]
            ordered_weights = np.array([[ordered(c, b, profile) for b in blocks]
                                        for c in blocks])
            polarized = (ordered_weights + ordered_weights.T)/2
            test("genuine ordered asymmetry", hs(ordered_weights-polarized) > eps)
            aa = x.conj().T@(np.repeat(f, 2)[:, None]*x)
            bb = z.conj().T@(np.repeat(g, 2)[:, None]*z)
            labels = np.stack([np.repeat(h == c, 2) for c in heights])
            spectral = (q*q/2)*(aa.T*bb)*np.outer(tvec, tvec)
            equal("trace formula", polarized, labels@spectral@labels.T)
            equal("uncut partner square", polarized.sum(),
                  .5*q*q*np.sum(abs(raw)**2*np.kron(profile, np.ones((2, 2)))))
            sharp_pairs(polarized, heights, f, g, y)
    s = q*t[t > 0]
    for i in range(len(s)):
        for j in range(i):
            le("height difference", s[i]*s[j]*np.log(h[i]/h[j])**2,
               (s[i]-s[j])**2)


def check_pins():
    root = Path(__file__).absolute().parent
    for tag in ("trace", "jump", "ratio"):
        doc = (root / f"overlap_window_{tag}_dec27.md").read_text()
        refs = re.findall(r"\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", doc)
        test("list present", len(refs) >= 7)
        for name, expected in refs:
            body = (root/name).read_bytes()
            oid = hashlib.sha1(b"blob %d\0" % len(body)+body).hexdigest()
            test("git pin", oid == expected)


if __name__ == "__main__":
    check_pins()
    for j in range(12):
        experiment(7 + j % 5)
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    print(f"Passed {sum(counts.values())} finite checks")
