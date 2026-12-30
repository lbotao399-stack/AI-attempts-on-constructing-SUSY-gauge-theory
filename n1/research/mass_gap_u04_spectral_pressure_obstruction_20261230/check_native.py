#!/usr/bin/env python3
"""Falsification tests on genuine finite SU(2) overlap matrices. No ensemble inference."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy

src = Path(__file__).resolve().parents[1]/"mass_gap_u12_link_differentiation_20261229"/"check_links.py"
if sha256(src.read_bytes()).hexdigest() != "b4e3db94e872b3a4f231f38b3a3d6b1c2de448735065646fff16ec49d8de7d41":
    raise RuntimeError("unexpected original link builder")
b = runpy.run_path(str(src))
np, axes, sites = b["np"], b["axes"], b["sites"]
eye, charge, dirs = b["Id"], b["C"], b["dirs"]
adj, move, turn = b["adjoint"], b["advance"], b["rotor"]
dim = len(eye)
rng = np.random.default_rng(3051787)
checks, errors = Counter(), {}


def eq(name, x, y, tol=1e-8):
    d = float(np.max(np.abs(x-y))/max(1., np.max(np.abs(y))))
    if not d <= tol:
        raise AssertionError((name, d, tol))
    errors[name] = max(errors.get(name, 0.), d)
    checks[name] += 1


def color(u):
    return b["color"](u, np.zeros_like(u))[0]


def make(force, offset, noise):
    u = {}
    for x in sites:
        for j in dirs:
            v = turn(axes[force], offset)
            if noise:
                v = turn(axes[(sum(x)+j) % 3], rng.uniform(-noise, noise)) @ v
            u[x, j] = v
    return u


def native(u):
    du = {i: np.zeros_like(a) for i, a in u.items()}
    for x in sites:
        for j, k in b["combinations"](dirs, 2):
            v, _ = b["plaquette"](u, du, x, j, k)
            eq("strict collar", max(0., 240**2*(2-np.trace(v).real)-.05), 0.)
    h, _ = b["wilson"](u, du)
    return b["via_spectrum"](h)


def lift(r):
    q = np.zeros((dim, dim))
    for i, x in enumerate(sites):
        q[12*i:12*i+12, 12*i:12*i+12] = np.kron(np.eye(4), r[x])
    return q


def tree(u):
    root = sites[0]

    def loop(j):
        v = u[root, j] @ u[move(root, j), j]
        return -.5*np.einsum("aij,ji->a", axes, v).real

    def normalized(x):
        return x/np.linalg.norm(x)

    v, w = loop(0), loop(1)
    area = np.linalg.norm(np.cross(v, w))
    if area < 1e-14:
        return None
    first, third = normalized(v), normalized(np.cross(v, w))
    r = {root: np.stack([first, np.cross(third, first), third], axis=1)}
    for x in sites[1:]:
        j = x.index(1)
        y = move(x, j)
        r[x] = color(u[y, j]).T @ r[y]
    return lift(r)


def border(a, f):
    return np.block([[a, f.T], [f, np.zeros((len(f), len(f)))]])


def first_pairs(a, sigma, rows, need):
    # Use the skew partner in each positive eigenspace. Arbitrary SVD columns
    # across a multiple singular value need not form a saturating skew pair.
    cols = []
    while len(cols) < need:
        # Take a well-resolved residual in the next spectral prefix, even when
        # that prefix cuts through a multiply degenerate singular space.
        i = len(cols)
        c = sigma[i]
        end = i+1 if c <= 1e-9 else i+2
        vset = adj(rows[:end]).copy()
        if cols:
            q = np.stack(cols, axis=1)
            for _ in range(2):
                vset -= q @ (adj(q) @ vset)
        v = vset[:, np.argmax(np.linalg.norm(vset, axis=0))]
        v = v/np.linalg.norm(v)
        eq("prefix height", np.linalg.norm(a @ v), c)
        cols.append(v)
        if c > 1e-9:
            w = -(a @ v).conj()/c
            eq("skew partner", a @ w, c*v.conj())
            cols.append(w)
    f = np.array(cols).conj()
    eq("orthonormal rows", f @ adj(f), np.eye(need))
    return f


def verify(u, null, has_frame):
    d = native(u)
    h = {x: turn(axes[rng.integers(3)], rng.uniform(-2., 2.)) for x in sites}
    ut = {(x, j): h[x] @ v @ adj(h[move(x, j)]) for (x, j), v in u.items()}
    dt = native(ut)
    q = lift({x: color(h[x]) for x in sites})
    eq("gauge rotation", dt, q @ d @ q.T)
    eq("orientation", np.linalg.det(q), 1.)
    frame = tree(u)
    eq("frame branch", int(frame is not None), int(has_frame))
    if has_frame:
        eq("tree covariance", tree(ut), q @ frame, 2e-7)
        eq("tree orientation", np.linalg.det(frame), 1.)
    sv = np.linalg.svd(d, compute_uv=False)[::-1]
    eq("zero modes", np.sum(sv < 1e-9), null)
    space = .37
    for m in (0., .006, .25, 1.):
        a = charge @ (m*eye+(1-m)*d)
        ag = charge @ (m*eye+(1-m)*dt)
        _, val, rows = np.linalg.svd(a)
        val, rows = val[::-1], rows[::-1]
        eq("native squared", val**2, m*m+(1-m*m)*sv**2)
        eq("multiplicity", val[::2], val[1::2])
        f = np.sqrt(space)*first_pairs(a, val, rows, 32)
        for k in (2, 4, 8, 12, 24, 32):
            mat = border(a, f[:k])
            if not m and k < null:
                eq("unsaturated", len(mat)-np.linalg.matrix_rank(mat, tol=1e-8), null-k)
                continue
            expected = k*np.log(space)+np.log(val[k:]).sum()
            det = np.linalg.slogdet(mat)[1]
            eq("attained optimum", det, expected)
            eq("gauge optimum", np.linalg.slogdet(border(ag, f[:k] @ q.T))[1], expected)
        if m or not null:
            # A row is not a conjugated column in the equation itself.
            w = .75*rows[0].conj()
            cap = val[0]
            y = np.array([w.conj(), w @ a/cap])*np.sqrt(space)
            eq("physical length", np.linalg.norm(y, axis=1), np.full(2, .75*np.sqrt(space)))
            expected = space*.75**2/cap
            eq("row equation", y[1] @ np.linalg.solve(a, y[0]), expected)
            eq("ordered sign", y[0] @ np.linalg.solve(a, y[1]), -expected)
            eq("contact squared", np.linalg.slogdet(border(a, y))[1],
               np.linalg.slogdet(a)[1]+2*np.log(expected))
        for p in (1, 2, 4, 13):
            s, t = .017, .2
            height = np.sqrt(m*m+(1-m*m)*sv**2)
            ratio = (np.log(height**(2*p)+t**(2*p))-np.log(height**(2*p)+s**(2*p))).sum()/(4*p)
            loss = (1+np.log1p(t**(2*p)/(m**(2*p)+s**(2*p))))/(4*p)
            count = np.sum(1/(1+(height/t)**(2*p)))
            eq("trace inequality", max(0., ratio-loss*count), 0.)


if __name__ == "__main__":
    for axis, angle, noise, nullity, framed in (
            (0, 0., 0., 0, False), (1, 0., 1e-4, 0, True), (2, .14, 1e-4, 0, True),
            (1, np.pi/4, 0., 8, False), (2, np.pi/4, 0., 8, False)):
        verify(make(axis, angle, noise), nullity, framed)
    print(f"PASS {sum(checks.values())} numerical tests on five backgrounds of dimension {dim}")
    print(dict(sorted(checks.items())))
    print("Worst relative to max(1,reference)", max(errors.values()))
