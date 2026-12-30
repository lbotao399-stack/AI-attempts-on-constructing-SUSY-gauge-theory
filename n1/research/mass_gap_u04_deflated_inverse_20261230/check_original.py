"""Compare actual column draws, inverse solves and AP cofactor sums.

No gauge-law samples are used. The tests reconstruct the original
operators from links in the positive collar and exercise conditional
column draws with a fixed seed.
"""
from collections import Counter
from hashlib import sha256
from math import factorial
from pathlib import Path
import runpy

src = Path(__file__).resolve().parents[1]/"mass_gap_u04_actual_ward_gram_20261230"/"check_overlap.py"
if sha256(src.read_bytes()).hexdigest() != "8bc56cac469b4d901134dc84851c769de84cac89963064f9e8ae56d4d94bab1c":
    raise RuntimeError("unexpected original gauge and overlap builder")
w = runpy.run_path(str(src))
np, check, bound, gram, adj, build, C, I = (
    w[k] for k in ("np", "check", "bound", "gram", "adj", "link", "C", "eye"))
n, q = len(C), 16
rng = np.random.default_rng(930192)
events = Counter()
ratios = []


def backgrounds():
    for axis, angle, noise, nullity in [
        (0, 0., False, 0), (0, 0., True, 0), (0, .3, True, 0),
        (2, .5, False, 0), (0, np.pi/4-.05, True, 0), (2, np.pi/4-.003, False, 0),
        (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        d = build(axis, angle, noise)
        check("GW", d+adj(d), 2*gram(d))
        y = np.linalg.svd(C @ d, compute_uv=False)**2
        check("massless nullity", (y < 1e-22).sum(), nullity)
        yield d, y


def cofactor(h, b):
    # Forward recurrence retaining, or dropping, each level h. No
    # division by the ordinary vacuum or by individual levels.
    row = np.full(q+1, -np.inf)
    row[0] = 0.
    shift = 4*np.log(b) if b else -np.inf
    for v in h:
        omit = row[:-1]+shift
        row += 2*np.log(v)
        row[1:] = np.logaddexp(row[1:], omit)
    return np.logaddexp.reduce(row)/8


def truncation(x):
    row = np.zeros(q+1)
    row[0] = 1.
    for v in x:
        row[1:] += v*row[:-1]
    return row


def trial(B, levels, apply, logt, logr, compare):
    # The actual updates use the diagonal of B* B, previously selected
    # orthonormal columns, and at most two new solves per pivot. The
    # separately maintained dense M checks the recurrence after each step.
    initial = np.sum(abs(B)**2, axis=0)
    weights = initial.copy()
    U = np.empty((n, 0), dtype=complex)
    M = B.copy()
    logz = 0.
    for k in range(q):
        if compare:
            exact = np.sum(abs(M)**2, axis=0)
            check("diagonal update", weights, exact)
            check("implicit residual", M, B-U @ (adj(U) @ B))
        bound("nonnegative up to roundoff", -1e-8, weights.min())
        a = np.append(1., np.maximum(0., weights))
        cost = a.sum()
        bound("optimal tail", 1+levels[k:].sum(), cost)
        bound("decreasing", cost, 1+initial.sum())
        check("probabilities", (a/cost).sum(), 1.)
        logz += np.log(cost)
        i = rng.choice(n+1, p=a/cost)-1
        if i == -1:
            events["skips"] += 1
            continue
        events["pivots"] += 1
        v = apply(I[:, i])
        for _ in range(2):
            v -= U @ (adj(U) @ v)
        check("chosen column", np.vdot(v, v), weights[i])
        if compare:
            check("solve vs dense", v, M[:, i])
        u = v/np.linalg.norm(v)
        U = np.column_stack((U, u))
        check("orthonormal", adj(U) @ U, np.eye(U.shape[1]))
        image = apply(u)
        weights -= abs(image)**2
        weights[i] = 0.
        M -= np.outer(u, u.conj() @ M)
    bound("every trial", logr, logz)
    bound("upper envelope", logz, q*np.log1p(initial.sum()))
    ratios.append(float(np.exp((logz-logt)/8)))
    if logz > logt+8*np.log(51.):
        events["above 51"] += 1


def actual(d, y):
    for m in (.025, .2, 1.):
        A = C @ (m*I+(1-m)*d)
        H = gram(A)
        h = np.sort(m*m+(1-m*m)*y)
        check("ordered spectrum", np.linalg.eigvalsh(H), h)
        check("skew", A.T, -A)
        base = np.linalg.slogdet(A)[1]/2
        check("ordinary Pfaffian norm", base, np.log(h).sum()/4)
        inverse = np.linalg.solve(H, I)
        for b in (0., .03, .15, .8):
            B = b**2*inverse
            check("positive sea solve", H @ B, b*b*I)
            check("self-adjoint", adj(B), B)
            x = b**4/h**2
            check("inverse levels", np.linalg.svd(B, compute_uv=False)**2, x)
            logt = np.log(truncation(x).sum())
            check("cofactor normalization", base+logt/8, cofactor(h, b))
            logs = np.array([np.log1p(x[k:].sum()) for k in range(q)])
            logr = logs.sum()
            bound("lower", logt, logr)
            bound("upper", logr, logt+np.log(float(factorial(q))))
            # A direct determinant evaluation at a regular point checks
            # the weighted sum rule on the physical basis.
            t = 1/(1+x[0])
            shifted = I+t*gram(B)
            P = B @ np.linalg.solve(shifted, adj(B))
            gain = B-t*P @ B
            check("weighted derivative", t*np.vdot(B, gain), np.sum(t*x/(1+t*x)))
            if b:
                i = int(np.argmax(np.sum(abs(B)**2, axis=0)))
                u = B[:, i]/np.linalg.norm(B[:, i])
                M = B-np.outer(u, u.conj() @ B)
                check("one physical pivot",
                      np.exp(np.linalg.slogdet(I+t*gram(M))[1]-np.linalg.slogdet(shifted)[1]),
                      1-t*np.vdot(u, P @ u))
            trial(B, x, lambda v: b*b*np.linalg.solve(H, v), logt, logr, True)
            for _ in range(4):
                trial(B, x, lambda v: B @ v, logt, logr, False)


if __name__ == "__main__":
    for D, grid in backgrounds():
        actual(D, grid)
    print("PASS", sum(w["stats"].values()), "checks on eight AP backgrounds")
    print("Draws", len(ratios), "range of observed ratios", min(ratios), max(ratios))
    print("Events", dict(sorted(events.items())))
    print("Worst scaled equality error", max(w["worst"].values()))
    print(dict(sorted(w["stats"].items())))
