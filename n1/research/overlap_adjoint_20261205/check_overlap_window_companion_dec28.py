"""Issue 305, adjoint overlap D01.2. Layers, Companion and Plateau.

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Tests finite identities, norm inequalities and the actual AP half overlap.
No assertion about gauge integration, a decay rate or a cutoff limit.
"""
from collections import Counter
from pathlib import Path
import hashlib
import math
import re
import runpy

import numpy as np


ROOT = Path(__file__).resolve().parent
rng = np.random.default_rng(3051228)
counts = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    counts[name] += 1


def equal(name, a, b):
    check(name, np.allclose(a, b, atol=2.e-8, rtol=2.e-8))


def le(name, a, b):
    check(name, a <= b + 2.e-8*(1 + abs(b)))


def oid(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def inputs():
    for tag in ("propagation", "companion", "plateau"):
        note = ROOT / f"overlap_window_{tag}_dec28.md"
        refs = re.findall(r"\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", note.read_text())
        check("references", len(refs) >= 4)
        for name, expected in refs:
            check("source blob", oid(ROOT / name) == expected)
    tags = ROOT / "check_overlap_antiperiodic_tags_dec25.py"
    check("literal overlap program", oid(tags) == "98391894a481f81b57d706c7c7bed7540609cdeb")
    return runpy.run_path(str(tags))


def sv(x):
    return np.linalg.svd(x, compute_uv=False)


def op(x):
    return sv(x)[0]


def hs(x):
    return np.linalg.norm(x.ravel())


def cut(x, m):
    u, s, vh = np.linalg.svd(x, full_matrices=False)
    return (u[:, m:]*s[m:])@vh[m:, :]


def complex_matrix(n):
    return (rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))/np.sqrt(n)


def interpolate(n):
    a, b, c, left, right = [complex_matrix(n) for _ in range(5)]
    if n % 3 == 0:
        a[:, -2:] = 0
        b[::2] = 0
    left /= op(left)
    right /= op(right)
    alpha = rng.uniform(.005, .8)
    error = complex_matrix(n)*rng.choice([0, 1.e-5, .02])
    t = a@left@b@right@c/alpha**2 + error
    for budget in [(0, 0, 0, 0), (1, 0, 3, 1), (0, 3, 0, 2), (0, 0, n, 0)]:
        m = sum(budget)
        x = np.linalg.norm(sv(t)[budget[0]:])
        aa, bb, cc = [cut(v, k) for v, k in zip([a, b, c], budget[1:])]
        y = hs(aa)*hs(bb)*hs(cc)
        w = aa@left@bb@right@cc
        s = sv(w)
        for j in range(1, 1 + (n+2)//3):
            le("triple product", s[3*j-3], y*j**(-1.5))
        st = sv(t)[m:]
        bound = sv(w/alpha**2 + error)[:len(st)]
        check("truncated interlacing", np.all(st <= bound + 1.e-8))
        for k in range(n + 1):
            le("two trace tails", st.sum(), np.sqrt(k)*x +
               16*y/(alpha**2*np.sqrt(max(k, 1))) + sv(error).sum())
        le("balanced tail", alpha*st.sum(),
           20*np.sqrt(x*y) + alpha*sv(error).sum())
        le("four budgets", alpha*sv(t).sum(),
           alpha*np.sqrt(m)*hs(t) + 20*np.sqrt(x*y) + alpha*sv(error).sum())


def delta(phi, y):
    return (phi[:, None] - phi[None, :])*y


def restrict(a, p, q):
    return a[np.ix_(p, q)]


def layer(d, k, h, a, q):
    v = np.eye(len(k)) + k
    p, u, z, r = h == 0, (h == 1) | (h == 2), (h == 3) | (h == 4), h == 5
    first = np.clip(2.-h, 0, 1)
    second = np.clip(4.-h, 0, 1)
    f, g = -delta(first, d), -delta(second, d)
    i = f*u[:, None]*u[None, :]
    j = g*z[:, None]*z[None, :]
    t = restrict(q*k, p, r)
    aa, bb, cc = restrict(q*k, p, u), restrict(q*k, u, z), restrict(q*k, z, r)
    l, m = restrict(i, u, u)/a, restrict(j, z, z)/a
    main = aa@l@bb@m@cc/(q/a)**2
    err1 = q*restrict(v@(f-i)@v, p, r)
    err2 = q*restrict(v@i@v@(g-j)@v, p, r)
    equal("inverse commutator", delta(first, v), v@f@v)
    equal("two-layer identity", t, main + err1 + err2)
    check("retained nonzero errors", hs(err1)+hs(err2) > 1.e-14)
    check("retained main term", hs(main) > 1.e-14)
    le("two-layer trace", sv(t).sum(),
       hs(aa)*op(l)*op(bb)*op(m)*hs(cc)/(q/a)**2 +
       sv(err1).sum() + sv(err2).sum())
    return p, r, first, second


def shape_fn(x):
    w = np.asarray(x >= 2., dtype=float)
    mid = (x > 1) & (x < 2)
    t = x[mid] - 1
    first = np.exp(-1/t)
    w[mid] = first/(first + np.exp(-1/(1-t)))
    return w


def companion(eye, d, k, phi, psi, p, r, a, q, lam, t, vec):
    def spectral(values):
        return (vec*values)@vec.conj().T

    h = 1/np.sqrt(1+t**2)
    weight = shape_fn(h/lam)
    raw = spectral(q*1j*t*weight)
    alpha = q/a
    cayley = 2*np.linalg.inv(eye + lam*k) - eye
    equal("unitary", cayley.conj().T@cayley, eye)
    equal("circle height", raw, q*k@spectral(weight))
    small = restrict(raw, p, r)
    for orient in (-1, 1):
        s = np.linalg.inv(eye + orient*lam*k)
        g = k@s
        big_t = np.linalg.inv(orient*lam*eye + (1-orient*lam)*d)
        equal("T formula", big_t, eye + (1-orient*lam)*g)
        equal("signed derivative", delta(phi, g), -big_t@delta(phi, d)@big_t)
        equal("first commutator", delta(phi, g), s@delta(phi, k)@s)
        second = -orient*lam*(delta(phi, s)@delta(psi, k)@s +
                              s@delta(phi, delta(psi, k))@s +
                              s@delta(psi, k)@delta(phi, s))
        equal("second commutator", second, delta(phi, delta(psi, s)))
        equal("double restriction", restrict(second, p, r), restrict(s, p, r))
        for order in range(4):
            coeff = math.factorial(order)*(-1j*orient*lam*t)**order
            den = (1+1j*orient*lam*t)**(order+1)
            equal("analytic derivative", spectral(1j*t*coeff/den),
                  (-1)**order*math.factorial(order)*g@np.linalg.matrix_power(eye-s, order))
        for n in (1, 2, 5):
            uk = np.linalg.matrix_power(cayley, orient*n)
            total = sum(np.linalg.matrix_power(2*s-eye, j) for j in range(n))
            equal("both signed powers", (q/lam)*(uk-eye), -2*orient*q*g@total)
            partial = np.diag(p.astype(float))
            unit = 2*s-eye
            result = np.zeros_like(unit)
            for j in range(1, n+1):
                inside = np.diag((2*(1-phi) <= j/n).astype(float))
                result += partial@unit@(eye-inside)@np.linalg.matrix_power(unit, n-j)
                partial = partial@unit@inside
            equal("first advance", result[:, r], (p[:, None]*uk)[:, r])
    size = 4096
    angle = 2*np.pi*np.arange(size)/size
    x = -np.tan(angle/2)
    hz = 1j*x*shape_fn(1/np.sqrt(x*x+lam*lam))
    fourier = np.fft.fft(hz)/size
    freq = np.arange(-1023, 1024)
    phase = -2*np.arctan(lam*t)
    direct = fourier[freq]@np.exp(1j*freq[:, None]*phase[None, :])
    equal("circle Fourier", (q/lam)*direct, q*1j*t*weight)
    equal("truncated profile", restrict((q/lam)*spectral(direct), p, r), small)
    for b in (.04, .5, 1., 7., 60.):
        clip = np.clip(-q*t, -alpha/b, alpha/b)
        h_clip = spectral(clip)
        diff = delta(phi, h_clip)
        le("clipped pairing", hs(diff)**2, np.vdot(diff, delta(phi, 1j*q*k)).real)
        le("absolute clip", hs(delta(phi, spectral(abs(clip)))), hs(diff))
    for b in (.25, 2., 7.):
        sharp = spectral(q*1j*t*(h/a >= b))
        le("sharp times companion", abs(np.vdot(small, restrict(sharp, p, r))),
           alpha/b*sv(small).sum())

def full_ap(source, shape, strength):
    links = {(x, mu): source["adjoint"](rng, strength)
             for x in source["itertools"].product(*map(range, shape)) for mu in range(4)}
    d, sites, _ = source["overlap"](lambda x, mu: links[x, mu], shape)
    charge = np.kron(np.eye(len(sites)), np.kron(source["CHARGE"], np.eye(3)))
    eye = np.eye(len(d))
    k = np.linalg.inv(d) - eye
    equal("circle relation", d + d.conj().T, 2*d.conj().T@d)
    equal("skew adjoint", k, -k.conj().T)
    equal("charge skew", charge@d, -(charge@d).T)
    equal("centered sign", k@np.linalg.inv(charge), np.linalg.inv(charge@d)-np.linalg.inv(charge))
    height = np.repeat([sum(min(x, n-x) for x, n in zip(site, shape))
                        for site in sites], 12)
    a, q = .14, .016
    p, r, phi, psi = layer(d, k, height, a, q)
    t, vec = np.linalg.eigh(-1j*k)
    equal("actual heights", sv(d), np.sort(1/np.sqrt(1+t*t))[::-1])
    for lam in (.03, .25, .58, .94, 1.):
        companion(eye, d, k, phi, psi, p, r, a, q, lam, t, vec)


if __name__ == "__main__":
    source = inputs()
    for size in range(9, 36):
        interpolate(size)
    for strength in (.004, .12, .31):
        full_ap(source, (2, 2, 2, 4), strength)
    for name, count in sorted(counts.items()):
        print(name, count)
    print("Passed", sum(counts.values()), "checks in", len(counts), "groups")
