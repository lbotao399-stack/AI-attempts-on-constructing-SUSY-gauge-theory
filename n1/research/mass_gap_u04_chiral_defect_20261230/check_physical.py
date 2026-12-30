"""Numerical probes on the original antiperiodic adjoint lattice.

Use the exact checkers' small rational pencils for nonzero index tests.
Every gauge background tested here has index zero.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import runpy

src = Path(__file__).resolve().parents[1]/"mass_gap_u04_centered_border_20261230"/"check_native.py"
if sha256(src.read_bytes()).hexdigest() != "c09b24616a763ee9de2bcf8d032fa3822c88759ea392002684c78c5f9f761f3d":
    raise RuntimeError("unexpected centered checker")
c = runpy.run_path(str(src))
w, np, I, C = (c[k] for k in ["w", "np", "I", "C"])
G = w["b"]["G"]
check, bound, pad, adj, link = (w[k] for k in ["check", "bound", "pad", "adj", "link"])
N = len(C)
rng = np.random.default_rng(17191810)
zero, near = 2e-11, 1e-7
stats = Counter()


def record(name, ok):
    if not ok:
        raise AssertionError(name)
    stats[name] += 1


def log_reference(sigma, b, p, q):
    # Log-sum-exp convolution. No inverses are needed, even at exact zero.
    q = min(q, N)
    t = np.full(q+1, -np.inf)
    t[0] = 0.
    for s in sigma:
        shift = t[:-1]+2*p*np.log(b)
        if s == 0.:
            t[:] = -np.inf
        else:
            t += 2*p*np.log(s)
        t[1:] = np.logaddexp(t[1:], shift)
    return np.logaddexp.reduce(t)/(4*p)


def populations(sigma, m):
    # sigma in increasing order. Clip roundoff at a known null threshold.
    for b in [.05, .5, 1.]:
        for p in [1, 2, 4]:
            full = np.log(sigma**(2*p)+b**(2*p)).sum()/(4*p)
            check("full convolution", log_reference(sigma, b, p, N), full)
            prev = -np.inf
            for q in [0, 1, 2, 4, 7, 8, 12, 24]:
                val = log_reference(sigma, b, p, q)
                record("vanishing truncated degree", bool(np.isneginf(val)) == (q < sum(sigma == 0)))
                record("monotone", prev <= val+near and val <= full+near)
                if np.isfinite(val):
                    cut = np.concatenate((np.maximum(b, sigma[:q]), sigma[q:]))
                    bound("hard by restricted", np.log(cut).sum()/2, val)
                prev = val
            if m > 0:
                base = np.log(sigma).sum()/2
                check("unraised volume", log_reference(sigma, b, p, 0), base)
                for h in [b/4, b/8, b/32]:
                    count = sum(sigma <= h*(1+1e-10))
                    if count >= 4:
                        lifted = log_reference(sigma, b, p, 8*p)
                        bound("sharp count", 2*np.log(count)+base, np.log(16)+2*np.log(h/b)+lifted)
    # Probe the true Gram matrix in a later test. Here test the limiting gate
    # including exact multiplicities, even when a level is near another.
    for h in [.05, .45, 1.]:
        x = (sigma/h)**2
        x[abs(x-1.) < zero] = 1.
        inside, outside = x <= 1, x > 1
        for p in [1, 2, 4, 16]:
            t = x**p
            gate = 3*2/(t+2)-2/(t+1)
            check("fraction gate", gate, (4*t+2)/((t+1)*(t+2)))
            bound("gate below", 1., np.min(gate[inside]) if inside.any() else 1.)
            bound("gate above", np.max(gate[outside]) if outside.any() else 1., 1.)


def pivot_read(H):
    # Local skew elimination avoids catastrophic cancellation among terms
    # of order one when the normalized word has very small amplitude.
    B = ((H-H.T)/2).astype(np.clongdouble)
    value = np.clongdouble(1.)
    while len(B):
        i, j = np.unravel_index(np.argmax(abs(np.triu(B, 1))), B.shape)
        if i == j:
            return 0j
        for x, y in [(0, i), (1, j)]:
            if x != y:
                B[[x, y], :] = B[[y, x], :]
                B[:, [x, y]] = B[:, [y, x]]
                value = -value
        a, u, v = B[0, 1], B[0, 2:], B[1, 2:]
        value *= a
        B = B[2:, 2:] + (np.outer(v, u)-np.outer(u, v))/a
    return value


def absolute_matchings(H):
    @lru_cache(None)
    def rec(indices):
        if not indices:
            return 1.
        return sum(abs(H[indices[0], i])*rec(indices[1:j+1]+indices[j+2:])
                   for j, i in enumerate(indices[1:]))
    return rec(tuple(range(len(H))))


def arrays():
    for a, b in [(1, 0), (1, 1), (2, 0), (4, 0), (3, 1), (2, 2),
                 (2, 4), (4, 4), (0, 4), (3, 5), (10, 0)]:
        signs = np.array([1]*a+[-1]*b)
        f = rng.normal(size=(a+b, N))+1j*rng.normal(size=(a+b, N))
        f *= np.diag(G).real == signs[:, None]
        f /= np.linalg.norm(f, axis=1)[:, None]
        yield f, signs


def actual(D, nullity, extra=None):
    A0 = C @ D
    opp = G @ (I-2*D)
    nu = np.trace(G @ (I-D))
    check("index on tested gauge", nu, 0)
    check("paired bulk", G @ A0, -A0 @ opp)
    check("unit right grade", adj(opp) @ opp, I)
    s0 = np.sort(np.linalg.svd(A0, compute_uv=False))
    check("massless nullity", sum(s0 < zero), nullity)
    allrows = list(arrays())
    if extra is not None:
        signs = np.rint(np.diag(extra @ G @ adj(extra)).real /
                        np.sum(abs(extra)**2, axis=1)).astype(int)
        check("transported grading", extra @ G, signs[:, None]*extra)
        allrows += [(extra, signs)]
    for m in [0., 1/128, 1/16, .5, 1.]:
        Z = m*I+(1-m)*D
        A = C @ Z
        T = Z-I
        s = np.sort(np.linalg.svd(A, compute_uv=False))
        check("massless gram transfer", s**2, m*m+(1-m*m)*s0**2)
        s[s < zero] = 0.
        bound("spectral floor", m, min(s))
        check("exact contact intertwiner", T @ opp, G @ T)
        populations(s, m)
        if m or not nullity:
            inv = np.linalg.solve(A, I)
            full = np.linalg.slogdet(A)[1]
        for p in (1, 2, 3):
            P = np.linalg.matrix_power(adj(A) @ A, p)
            h = .65
            def read(c):
                x = c*h**(2*p)
                return x*np.trace(np.linalg.solve(P+x*I, I)).real
            check("actual two trace gate", 3*read(2)-2*read(1),
                  sum(6/(2+(s/h)**(2*p))-2/(1+(s/h)**(2*p))))
        for f, signs in allrows:
            k = len(f)
            x = f @ T
            defect = pad(A0, x, f)
            B = pad(A, x, f)
            L = np.block([[G, np.zeros((N, k))], [np.zeros((k, N)), -np.diag(signs)]])
            R = np.block([[opp, np.zeros((N, k))], [np.zeros((k, N)), -np.diag(signs)]])
            check("two grades", L @ defect, -defect @ R)
            gap = sum(np.linalg.svd(defect, compute_uv=False) < zero)
            discrepancy = int(abs(sum(signs)))
            bound("rank lower bound", discrepancy, gap)
            check("trace gap", np.trace(L)+np.trace(R), 2*(nu-sum(signs)))
            if m == 1.:
                check("mass-one vanishing", np.linalg.det(B), 0.)
                continue
            if (not m and gap) or k % 2:
                bound("singular consistency", min(np.linalg.svd(B, compute_uv=False)), zero)
                continue
            _, value = np.linalg.slogdet(B)
            if not np.isfinite(value):
                stats["exact zero at nonzero mass"] += 1
                continue
            if m or not nullity:
                H = -f @ (inv+C) @ f.T
                check("skew contraction", H, -H.T)
                rec = c["skew_read"](H)(tuple(range(k)))
                val = pivot_read(H)
                base = max(1., absolute_matchings(H))
                check("signed recurrence at matching scale", rec/base, val/base)
                record("positive inverse read", abs(val) > 0)
                check("independent ordered contraction", value, full+2*np.log(abs(val)))
            else:
                # Saturation at zero mass on a resonant toron. The bulk has
                # no inverse even though the whole border is nonsingular.
                K = np.block([[A, f.T], [-f, f @ C @ f.T]])
                check("saturated skew determinant", value, np.linalg.slogdet(K)[1])
            cost = k*np.log(1-m)+np.log(np.sum(abs(f)**2, axis=1)).sum()
            for d in {0, discrepancy, gap}:
                if d and not m:
                    raise AssertionError("nonzero massless defect")
                q = k+int(d)
                for b in (.1, .625, 1.):
                    if m > b:
                        continue
                    cut = np.concatenate((np.maximum(s[:q], b), s[q:]))
                    record("no unpaid zero", bool(np.all(cut > 0.)))
                    upper = cost+(d*np.log(m) if d else 0.)+np.log(cut).sum()-q*np.log(b)
                    bound("finite degree determinant", value, upper)
                    if d and b > m:
                        stats["genuine suppression"] += 1
                    if q < N and s[q] < b:
                        stats["unused levels retained"] += 1


if __name__ == "__main__":
    for axis, angle, perturb, null in [(0, 0., False, 0), (0, 0., True, 0),
                                      (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        actual(link(axis, angle, perturb), null)
    D, extra = c["moving"]()
    actual(D, 0, extra)
    stats.update(w["stats"])
    print("PASS", sum(stats.values()), "numerical checks and witnesses", dict(sorted(stats.items())))
    print("Worst scaled equality error", max(w["worst"].values()))
