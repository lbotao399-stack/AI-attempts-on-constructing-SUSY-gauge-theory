"""Numerical checks on genuine AP overlap matrices and moving slot rows."""
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import runpy

target = Path(__file__).resolve().parents[1]/"mass_gap_u04_actual_ward_gram_20261230"/"check_overlap.py"
if sha256(target.read_bytes()).hexdigest() != "8bc56cac469b4d901134dc84851c769de84cac89963064f9e8ae56d4d94bab1c":
    raise RuntimeError("unexpected overlap checker")
w = runpy.run_path(str(target))
b, np, C, I = (w[k] for k in ("b", "np", "C", "eye"))
check, bound, pad, adj = (w[k] for k in ("check", "bound", "pad", "adj"))
rng = np.random.default_rng(948)
N = len(C)


def skew_read(M):
    # Each value is an ordinary normalized expectation. When the
    # correction is included, it is a separate matching recurrence.
    @lru_cache(None)
    def pf(l):
        if not l:
            return 1.
        return sum((-1)**j*M[l[0], i]*pf(l[1:j+1]+l[j+2:])
                   for j, i in enumerate(l[1:]))
    return pf


def centered_read(M, J):
    ordinary = skew_read(M)
    def f(l, kept):
        if not l:
            return ordinary(kept)
        return f(l[1:], kept+l[:1]) + sum(
            (-1)**j * J[l[0], i] * f(l[1:j+1]+l[j+2:], kept)
            for j, i in enumerate(l[1:]))
    return f(tuple(range(len(M))), ())


def check_log(label, M, L):
    phase, log = np.linalg.slogdet(M)
    target_phase, target_log = L
    if not np.isfinite(log) or not np.isfinite(target_log):
        raise AssertionError((label, log, target_log))
    check(label+" sign", phase, target_phase)
    check(label+" log", log, target_log)


def moving():
    # Reconstruct centered forward-minus-backward rows with AP phases.
    U, dU = {}, {}
    for s in b["sites"]:
        for mu in b["dirs"]:
            U[s, mu] = b["rotor"](b["axes"][(sum(s)+mu) % 3], rng.uniform(-1e-4, 1e-4))
            dU[s, mu] = np.zeros((2, 2), complex)
    T = []
    for mu in b["dirs"]:
        A = np.zeros_like(I)
        for s in b["sites"]:
            k, l = 12*b["index"][s], 12*b["index"][b["advance"](s, mu)]
            R, _ = b["color"](U[s, mu], dU[s, mu])
            A[k:k+12, l:l+12] = (1-2*s[mu])*np.kron(np.eye(4), R)
        T.append((A-adj(A))/2)
    for s in b["sites"]:
        for mu, nu in b["combinations"](b["dirs"], 2):
            P, _ = b["plaquette"](U, dU, s, mu, nu)
            bound("moving collar", 240**2*(2-np.trace(P).real), 0.05)
    H, _ = b["wilson"](U, dU)
    D = b["via_spectrum"](H)
    L, R = T[0] @ T[1], T[1] @ T[0]
    bound("path order detected", 1e-6, np.max(abs(R-L)))
    F = np.asarray([L[0], R[3], I[1], I[4], T[2][7], T[2][10]])
    # Retain the whole contact, including the ordered transporter product.
    check("transported fine contact", -(F @ C @ F.T)[0, 1], L[0] @ R[0])
    return D, F


def run(D, null, extra=None):
    _, sigma, vh = np.linalg.svd(C @ D)
    check("nullity", np.sum(sigma < 1e-10), null)
    for m in [0., .025, .2, 1., 1.25]:
        Z = m*I+(1-m)*D
        A = C @ Z
        P = -(I+C @ A)
        check("contact coefficient", P, Z-I)
        bound("mass contraction", np.linalg.norm(P, 2), abs(1-m))
        singular = null and m == 0.
        if singular:
            F = vh[-null:]
            val = pad(A, F @ P, F)
            shadow = pad(A, F, F)
            check_log("saturation", val, np.linalg.slogdet(shadow))
            check("zero-mode price", np.linalg.slogdet(val)[1], np.log(sigma[:-null]).sum())
        else:
            inv = np.linalg.solve(A, I)
        s = np.linalg.svd(A, compute_uv=False)
        words = []
        for k in [1, 2, 4, 6, 8, 10]:
            X = rng.standard_normal((k, N)) + 1j*rng.standard_normal((k, N))
            words.append(X/np.linalg.norm(X, axis=1)[:, None])
        if extra is not None:
            words.append(extra)
        for F in words:
            k = len(F)
            X = F @ P
            B = pad(A, X, F)
            G = F @ C @ F.T
            skew = np.block([[A, F.T], [-F, G]])
            check("skew border", skew.T, -skew)
            check("exact shear", skew[N:, :] - (F @ C) @ skew[:N, :], B[N:, :])
            if m == 1:
                check("endpoint", np.linalg.det(B), 0.)
            else:
                for t in (.005, .05, .4, 1.):
                    bound("hard clip", np.linalg.slogdet(B)[1],
                          np.log(np.maximum(s, t)).sum() + k*np.log(abs(1-m)/t)
                          + 2*np.log(np.linalg.norm(F, axis=1)).sum())
            if not singular:
                M = -F @ inv @ F.T
                val = centered_read(M, -G)
                check("full correction", val, skew_read(M-G)(tuple(range(k))))
                check("Pfaffian square", val**2, np.linalg.det(M-G))
                if m == 1:
                    check("empty sea at mass one", val, 0.)
                if k % 2 == 0 and abs(val) > 1e-10:
                    phase, log = np.linalg.slogdet(A)
                    check_log("ordered phase", B, (phase*(val/abs(val))**2, log+2*np.log(abs(val))))
            if F is extra and m == 0:
                # Four plus-chirality entries and two minus. The centered
                # covariance has only opposite-chirality blocks here.
                # Test zero itself. The phase of zero is undefined.
                check("massless chiral cancellation", val, 0.)
                bound("chiral row determinant", abs(np.linalg.det(B)/np.linalg.det(A)), 1e-24)
                bound("chiral skew determinant", abs(np.linalg.det(skew)/np.linalg.det(A)), 1e-24)
            elif k % 2 == 0 and m != 1 and (not singular or k >= null):
                check_log("row elimination", B, np.linalg.slogdet(skew))


if __name__ == "__main__":
    for axis, angle, noise, nullity in [(0, 0., False, 0), (0, 0., True, 0),
                                      (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        run(w["link"](axis, angle, noise), nullity)
    D0, F0 = moving()
    run(D0, 0, F0)
    print("PASS", sum(w["stats"].values()), "numerical checks", dict(sorted(w["stats"].items())))
    print("Worst scaled error", max(w["worst"].values()))
