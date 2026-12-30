"""Numerical checks on original AP links, plus explicitly algebraic nonzero-index controls.

No samples from the interacting gauge law. Pfaffian phases are evaluated
with ordinary transpose, skew elimination and tracked permutation signs.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy

src = Path(__file__).resolve().parents[1]/"mass_gap_u04_actual_ward_gram_20261230"/"check_overlap.py"
if sha256(src.read_bytes()).hexdigest() != "8bc56cac469b4d901134dc84851c769de84cac89963064f9e8ae56d4d94bab1c":
    raise RuntimeError("unexpected gauge and overlap builder")
w = runpy.run_path(str(src))
np, check, adj, gram, build, C, I = (
    w[k] for k in ("np", "check", "adj", "gram", "link", "C", "eye"))
G = w["b"]["G"]
P = np.diag(np.tile(np.repeat([1., 0., 1., 0.], 3), len(I)//12))
steps = Counter()
h = np.log((1+np.sqrt(5.))/2)


def pf(a):
    """Return the phase and the logarithm of the modulus. All inputs should be nonsingular."""
    check("skew", a.T, -a)
    x = (a-a.T)*.5
    phase, logabs = 1.+0j, 0.
    if len(a) % 2:
        raise ValueError("odd dimension")
    for k in range(0, len(a), 2):
        i = k+1
        j = i + int(abs(x[k, i:]).argmax())
        if i != j:
            x[[i, j], k:] = x[[j, i], k:]
            x[k:, [i, j]] = x[k:, [j, i]]
            phase *= -1
        p = x[k, i]
        if not abs(p) > 1e-15:
            raise ArithmeticError((k, p))
        phase *= p/abs(p)
        logabs += np.log(abs(p))
        u, v = x[k, i+1:], x[i, i+1:]
        x[i+1:, i+1:] += (np.outer(v, u)-np.outer(u, v))/p
    steps["Pfaffians"] += 1
    return phase, logabs


def compare(name, left, right, z=0):
    check(name+" phase", left[0], right[0]*np.exp(1j*np.imag(z)))
    check(name+" log", left[1]-right[1], np.real(z))


def test(d, nullity, nu, family):
    n = len(d)
    J, Q, c, eye = (v[:n, :n] for v in (G, P, C, I))
    g = J.diagonal()
    check("charge swap", Q.T @ c, c @ (eye-Q))
    check("charge symmetry", d.T @ c, c @ d)
    check("GW", d + adj(d), 2*gram(d))
    check("real grading", J @ d, adj(d) @ J)
    check("nullity", (np.linalg.svd(d, compute_uv=False) < 1e-10).sum(), nullity)
    opp = J @ (eye-2*d)
    check("opposite square", opp @ opp, eye)
    check("mixed signs", J @ d, -d @ opp)
    check("trace", np.trace(J+opp)/2, nu)
    base = pf(c)
    # Each 12-slot spin-color block has Pf(C) = -1. The original
    # side-two torus has 16 blocks. The algebraic controls have three.
    check("orientation", base[0], (-1.)**(n//12))
    norm = pf(-c)
    check("unit log", base[1], 0.)
    for m in (.02, .45, 1., 1.75):
        dm = d+m*(eye-d)
        vac = pf(c @ dm)
        check("relative positive anchor", vac[0], base[0])
        for z in (0., h, -h, 2*h, -2*h, np.pi*.5j, -np.pi*.5j, .25+.42j, .3+2.4j):
            a, b = m*np.exp(z), m*np.exp(-z)
            u = np.where(g == 1., a, b)
            mass = np.diag(u)
            x, y = eye-Q @ mass, eye-(eye-Q) @ mass
            check("transpose exchange", x.T @ c, c @ y)
            check("product", y @ x, eye-mass)
            left = np.cosh(z/2)*eye+np.sinh(z/2)*J
            right = np.cosh(z/2)*eye+np.sinh(z/2)*opp
            pencil = d+mass @ (eye-d)
            check("axial transport", left @ dm @ right, pencil)
            ordered = c @ (eye-x @ (eye-d) @ y)
            actual = pf(ordered)
            compare("tilt", actual, vac, z*nu/2)
            compare("square", np.linalg.slogdet(c @ pencil), (actual[0]**2, 2*actual[1]))
            if z in (0., np.pi*.5j, .25+.42j):
                # Compute the full joint contact border without (1-mass)^-1.
                f = np.diag(np.sqrt(u.astype(complex)))
                border = np.block([[c @ d, f.T], [-f, -c+f @ c @ f.T]])
                border_pf = pf(border)
                compare("joint border", border_pf,
                        (actual[0]*norm[0], actual[1]+norm[1]))
                steps[family+" borders"] += 1
            steps[family+" ratios"] += 1
        for t in (0., .25, .95):
            w0 = 1-t*(1-m)
            mid = c @ (eye-t*(eye-m*Q) @ (eye-d) @ (eye-m*(eye-Q)))
            compare("diagonal path", pf(mid), pf(c @ (d+w0*(eye-d))))
    steps[family+" backgrounds"] += 1


def controls():
    # 36 slots, three blocks of four spins and three colors.
    # Each component is a grading-compatible 0 or 1 pair, conjugated
    # by an orthogonal basis change preserving c and J. No link claim.
    rng = np.random.default_rng(273)
    for a, b in [(1, 0), (0, 1), (2, 0), (0, 2), (9, 0), (0, 9), (4, 7), (3, 1), (7, 7)]:
        proj = np.zeros((36, 36))
        for sign, count in ((1, a), (-1, b)):
            U = np.linalg.qr(rng.standard_normal((9, 9)))[0][:, :count]
            for parity in (0, 1):
                idx = np.flatnonzero((G.diagonal()[:36] == sign) &
                                     (P.diagonal()[:36] == parity))
                proj[np.ix_(idx, idx)] = U @ U.T
        test(I[:36, :36]-proj, 2*(a+b), 2*(a-b), "algebraic")


if __name__ == "__main__":
    for axis, angle, noise, nullity in [
            (0, 0., False, 0), (0, 0., True, 0), (0, .3, True, 0),
            (2, .5, False, 0), (0, np.pi/4-.05, True, 0), (2, np.pi/4-.003, False, 0),
            (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        test(build(axis, angle, noise), nullity, 0, "link")
    controls()
    print("PASS", sum(w["stats"].values()), "checks", dict(steps))
    print("largest scaled error", "%.3g" % max(w["worst"].values()))
