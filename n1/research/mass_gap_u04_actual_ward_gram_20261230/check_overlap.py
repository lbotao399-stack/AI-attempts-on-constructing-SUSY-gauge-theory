"""Numerical falsification tests for the original regulator, using NumPy.

Run the pinned adjacent link builder. Its module sets single-thread
BLAS before importing NumPy. Each of the following four backgrounds
is in the positive plaquette collar, including the two flat torons.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy

source = Path(__file__).resolve().parents[1]/"mass_gap_u12_link_differentiation_20261229"/"check_links.py"
if sha256(source.read_bytes()).hexdigest() != "b4e3db94e872b3a4f231f38b3a3d6b1c2de448735065646fff16ec49d8de7d41":
    raise RuntimeError("unexpected link builder")
b = runpy.run_path(str(source))
np = b["np"]
rng = np.random.default_rng(271828)
C, eye, axes = b["C"], b["Id"], b["axes"]
N = len(eye)
tol = 1e-8
stats = Counter()
worst = {}


def check(label, x, y):
    e = float(np.max(np.abs(x-y))/max(1., np.max(np.abs(y))))
    if not e < tol:
        raise AssertionError((label, e))
    stats[label] += 1
    worst[label] = max(worst.get(label, 0.), e)


def bound(label, x, y):
    if not x <= y+tol*max(1., abs(y)):
        raise AssertionError((label, x, y))
    stats[label] += 1


def adj(a):
    return a.conj().T


def gram(a):
    return adj(a) @ a


def pad(a, x, y):
    return np.block([[a, y.T], [x, np.zeros((len(x), len(y)), dtype=complex)]])


def logdet(a):
    return np.linalg.slogdet(a)[1]


def link(operator, angle, perturb):
    U, dU = {}, {}
    for s in b["sites"]:
        for mu in b["dirs"]:
            V = b["rotor"](axes[operator], angle)
            if perturb:
                V = b["rotor"](axes[(mu+sum(s)) % 3], rng.uniform(-1e-4, 1e-4)) @ V
            U[s, mu] = V
            dU[s, mu] = np.zeros((2, 2), complex)
    for s in b["sites"]:
        for mu, nu in b["combinations"](b["dirs"], 2):
            P, _ = b["plaquette"](U, dU, s, mu, nu)
            bound("strict collar", 240**2*(2-np.trace(P).real), 0.05)
    H, _ = b["wilson"](U, dU)
    return b["via_spectrum"](H)


def verify(D, null):
    check("GW", D+adj(D), 2*gram(D))
    check("charge", gram(C), eye)
    A0 = C @ D
    _, sig, vh = np.linalg.svd(A0)
    check("flat nullity", np.sum(sig < 1e-10), null)
    if null:
        F = vh[-null:]
        # One row per zero vector, with the other singular directions
        # unchanged. Here the row determinant cost is actually attained.
        logval = logdet(pad(A0, F, F))
        if not np.isfinite(logval):
            raise AssertionError("lost the saturated word")
        check("nonzero at zero vacuum", logval, np.log(sig[:-null]).sum())
        t = sig[-null-1]/2
        check("sharp clip", logval+null*np.log(t), np.log(np.maximum(sig, t)).sum())
        check("discarding kernel kills read", int(np.linalg.matrix_rank(pad(A0, vh[:null], vh[:null]),
                                                                    tol=1e-9) < N+null), 1)
    for m in (0., 0.01, 0.5, 1.):
        A = C @ (m*eye+(1-m)*D)
        check("ordinary skew", A.T, -A)
        check("mass interpolation", gram(A), (1-m*m)*gram(A0)+m*m*eye)
        s = np.linalg.svd(A, compute_uv=False)
        for t in (0.05, 0.2, 0.7):
            R = (gram(A)+t*t*eye)
            M = np.sqrt((m*m+t*t)/(1+t*t))
            B = C @ (M*eye+(1-M)*D)
            check("test mass", R, (1+t*t)*gram(B))
            out = np.linalg.solve(R, np.linalg.solve(R, t**4*eye))
            value = np.linalg.norm(out)**2
            check("sum over columns", value, np.sum((t*t/(s**2+t*t))**4))
            count = np.sum(t**8/(s**8+t**8))
            bound("fourth lower", value, count)
            bound("fourth upper", count, 8*value)
            lp = np.log(s**8+t**8).sum()/16
            # Factor S^4+t^8 before computing the log determinant.
            # At a zero mode direct formation loses O(eps/t^8).
            half = np.linalg.matrix_power(gram(A), 2)+1j*t**4*eye
            hp = logdet(half)/8
            check("pressure", hp, lp)
            bound("soft vs hard", np.log(np.maximum(s, t)).sum()/2, lp)
            for k in (2, 4, 8, 10):
                Y = rng.standard_normal((k, N)) + 1j*rng.standard_normal((k, N))
                X = Y/np.linalg.norm(Y, axis=1)[:, None]
                val = logdet(pad(A, X, X))
                bound("raw word", val, 2*lp-k*np.log(t))
                bound("contraction", val, 0.)
                if not null or m > 0:
                    check("Schur sign", np.linalg.det(pad(A, X, X)),
                          np.linalg.det(A)*np.linalg.det(-X @ np.linalg.solve(A, X.T)))
    return float(sig.min())


def free_grid():
    # Independent scalar Fourier check. All four directions are AP.
    for n in (2, 4, 6, 8, 12, 16, 24, 32):
        p = (2*np.arange(n)+1)*np.pi/n
        W = 1-np.cos(p)
        Z = np.sin(p)**2
        def axes_sum(v):
            return (v[:, None, None, None]+v[None, :, None, None]+
                    v[None, None, :, None]+v[None, None, None, :])
        w, q = axes_sum(W)-1, axes_sum(Z)
        levels = (1+w/np.sqrt(w*w+q))/2
        bound("free lower", np.max((1+w)/16-levels), 0.)
        for t in (1e-6, 1/n, 3/n, 0.5, 1.):
            diag = np.mean((t*t/(levels+t*t))**4)
            bound("free physical units", diag, 4*t**4)
            mass = np.sqrt(t*t+0.5)
            r = (mass-t)/(mass+t)
            check("AP one-dimensional sum", np.mean(t*t/(t*t+W/4)),
                  (t/mass)*(1-r**n)/(1+r**n))


if __name__ == "__main__":
    minimum = []
    for axis, angle, noise, nullity in [(0, 0., False, 0), (0, 0., True, 0),
                                        (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        minimum.append(verify(link(axis, angle, noise), nullity))
    free_grid()
    print("PASS", sum(stats.values()), "numerical checks", dict(sorted(stats.items())))
    print("Minimum singular values", [float(f"{x:.5g}") for x in minimum])
    print("Worst scaled error", max(worst.values()))
