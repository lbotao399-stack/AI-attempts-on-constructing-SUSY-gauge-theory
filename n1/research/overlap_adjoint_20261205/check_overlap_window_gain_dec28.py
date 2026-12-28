"""Finite checks for the original two-row estimate and polar comparison.

Issue 305. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Use OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_gain_dec28.py.
Only checks finite identities and examples, without certifying analytic bounds.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import hashlib
import re
import runpy

import numpy as np


ROOT = Path(__file__).resolve().parent
rng = np.random.default_rng(30528129)
stats = Counter()
J = np.array([[0., 1.], [-1., 0.]])


def check(name, test):
    if not test:
        raise AssertionError((name, dict(stats)))
    stats[name] += 1


def close(name, a, b, tol=2.e-9):
    check(name, np.allclose(a, b, rtol=tol, atol=tol))


def adj(x):
    return np.swapaxes(x.conj(), -1, -2)


def inputs():
    def blob(file, expected):
        raw = (ROOT/file).read_bytes()
        code = hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()
        check("input blob", expected == code)
    for stem in "rows tangent isometry residue odd return product joined gain".split():
        text = (ROOT/f"overlap_window_{stem}_dec28.md").read_text()
        refs = re.findall(r"\]\(([^)]+\.md)\),?\s+(?:blob\s+)?\*\*([a-f0-9]{40})\*\*", text)
        check("dependency list", len(refs) >= 5)
        for file, expected in refs:
            blob(file, expected)
    file = "check_overlap_antiperiodic_tags_dec25.py"
    blob(file, "98391894a481f81b57d706c7c7bed7540609cdeb")
    return runpy.run_path(str(ROOT/file))


def quaternion(m, n, *batch):
    z = rng.normal(size=(*batch, 2*m, 2*n)) + 1j*rng.normal(size=(*batch, 2*m, 2*n))
    z[..., 1::2, ::2] = -z[..., ::2, 1::2].conj()
    z[..., 1::2, 1::2] = z[..., ::2, ::2].conj()
    return z/np.sqrt(4*n)


def left_polar(m):
    w, u = np.linalg.eigh(m@adj(m))
    return (u/np.sqrt(w))@adj(u)@m


def trace_norm(m):
    return np.linalg.svd(m, compute_uv=False).sum()


def spectrum(lib):
    # Free links give large degeneracies. Never resolve an eigenbasis.
    for eps, shape in product([0., .03, .19], [(2, 2, 2, 2), (4, 2, 2, 2)]):
        links = {(x, mu): lib["adjoint"](rng, eps) if eps else np.eye(3)
                 for x in product(*map(range, shape)) for mu in range(4)}
        d, sites, _ = lib["overlap"](lambda x, mu: links[x, mu], shape)
        ci = np.kron(np.eye(len(sites)), np.kron(lib["INVERSE"], np.eye(3)))
        chir = np.tile(np.repeat(np.diag(lib["CHIR"]).real, 3), len(sites))
        spin = ci*chir
        k = np.linalg.inv(d)-np.eye(len(d))
        close("anti-Hermitian", k+adj(k), 0.)
        close("anticommutation", k*chir+chir[:, None]*k, 0.)
        heights, v = np.linalg.eigh(adj(d)@d)
        check("positive test field", heights[0] > 1.e-6)
        groups = np.split(np.arange(len(d)), np.flatnonzero(np.diff(heights) > 1.e-10)+1)
        check("unsplit levels", all(len(g) % 4 == 0 for g in groups))
        ends = np.repeat([1, -1, 1, -1], 2)

        def sample():
            z = rng.normal(size=(4, len(d)))+1j*rng.normal(size=(4, len(d)))
            z *= chir[None, :] == ends[::2, None]
            b = np.empty((8, len(d)), complex)
            b[::2], b[1::2] = z, z.conj()@spin
            return b/np.sqrt(len(d))
        b = sample()
        t = .75*b+.15*sample()
        f = b-t
        r = f@k@ci
        total = 0.
        for i, s in enumerate(ends):
            cols = np.flatnonzero((chir == -s) & ((np.arange(len(d))//3) % 2 == 0))
            pair = r[[i, i ^ 1]] * np.array([1., (-1.)**i])[:, None]
            a, c = pair[:, cols], pair[:, cols+3]
            pos = a[0]*c[1]-a[1]*c[0]
            close("opposite two-line Pfaffian", pos, abs(a[0])**2+abs(c[0])**2)
            total += pos.real.sum()
        close("full inverse square", total, np.linalg.norm(f@k)**2)
        err = np.sqrt(total)*(np.linalg.norm(b)+np.linalg.norm(t))
        changes, contact, uncut = [], [], []
        rows, comparison = b@k, t@k
        for g in groups:
            v0 = v[:, g]

            def band(u, w):
                return u@v0@(adj(v0)@ci@w.T)
            x, y = band(rows, b), band(comparison, t)
            close("skew height", x+x.T, 0.)
            close("transpose error", band(f@k, t)+band(comparison, f).T, 0.)
            changes.append(trace_norm(x-y))
            contact.append(trace_norm(band(b, b)))
            uncut.append(trace_norm(x))
        check("all changes", sum(changes) <= err+1.e-9)
        check("all contacts", sum(contact) <= np.linalg.norm(b)**2+1.e-9)
        for index, g in enumerate(groups):
            c = np.sqrt(heights[g[0]])
            check("high complement", sum(uncut[index:]) <= err+np.linalg.norm(t)**2/c+1.e-9)


def exterior():
    # CAR computation of P(f-g,e) without dividing by the vacuum.
    n = 8
    spin = np.kron(np.eye(n//2), J)
    gamma = np.repeat([1., -1.], n//2)
    ci = spin*gamma
    sign = np.zeros((n, 1 << n))
    source = np.zeros(sign.shape, int)
    for i, bits in product(range(n), range(1 << n)):
        j = (i ^ 1) if i < 4 else i
        if (bits >> j) & 1 == int(i < 4):
            source[i, bits] = bits ^ (1 << j)
            sign[i, bits] = (-1)**((bits % (1 << j)).bit_count() + (i % 2 if i < 4 else 0))
    eye, bra = np.eye(n), (1 << 4)-1

    def read(ket, *rows):
        for row in reversed(rows):
            ket = row@(sign*ket[source])
        return ket[bra]

    def exterior_power(w):
        ket = np.zeros(1 << n, complex)
        for chosen in combinations(range(n), w.shape[1]):
            ket[sum(1 << j for j in chosen)] = np.linalg.det(w[list(chosen)])
        return ket

    survived = set()
    for rep in range(4):
        u, v = (left_polar(quaternion(2, 2)) for _ in range(2))
        zero = np.zeros_like(u)
        a, b = ([np.pi/2, .21] if not rep else rng.uniform(.3, 1.2, 2))
        ca = np.diag(np.repeat(np.cos([a, b]), 2))
        sa = np.diag(np.repeat(np.sin([a, b]), 2))
        frame = np.block([[u, zero], [zero, v]])@np.block([[ca, -sa], [sa, ca]])
        close("paired frame", frame@spin, spin@frame.conj())
        for chosen in product([False, True], repeat=4):
            w = frame[:, np.repeat(chosen, 2)]
            ket = exterior_power(w)
            proj = w@adj(w)
            d = np.vstack((proj[:4], (eye-proj)[4:]))
            val, basis = np.linalg.eigh(adj(d)@d)
            ker = basis[:, val < 1.e-11]
            e0 = ker@adj(ker)
            dims = tuple(int(round(np.trace(e0[i:i+4, i:i+4]).real)) for i in (0, 4))
            check("nonnegative vacuum", abs(ket[bra].imag) < 1.e-10 and ket[bra].real > -1.e-10)
            if not sum(dims):
                k = np.linalg.inv(d)-eye
            for s in [1, -1]:
                f, g = ((rng.normal(size=n)+1j*rng.normal(size=n))*(gamma == s)
                        for _ in range(2))
                l = f-g
                partner = l.conj()@spin
                sq = 0.
                for e in eye[::2][gamma[::2] == -s]:
                    def pair(z, t):
                        return -read(ket, z, t.conj()@spin, e, e@spin)
                    p = pair(l, l)
                    close("difference inside pair", p, pair(f, f)+pair(g, g)-pair(f, g)-pair(g, f))
                    check("positive at all ranks", abs(p.imag) < 1.e-9 and p.real >= -1.e-9)
                    sq += p.real
                    if abs(p) > 1.e-7:
                        survived.add(dims)
                    if sum(dims):
                        close("one filtered slot", read(ket, l@(eye-e0), e), 0.)
                        close("opposite singular", read(ket, l, e), 0.)
                    else:
                        close("ordered centered reading", read(ket, l, e), ket[bra]*(l@k@ci@e))
                if sum(dims):
                    value = read(ket, l, partner)
                    close("same pair lives at zero", value, read(ket, l@e0, partner@e0))
                    if abs(value) > 1.e-7:
                        survived.add(dims)
                else:
                    close("undivided square", sq, ket[bra]*np.linalg.norm(l@k)**2)
                    # The probe is on the left. Keep all three hits,
                    # including the interior pair of the odd word.
                    test = (rng.normal(size=(4, n))+1j*rng.normal(size=(4, n)))/np.sqrt(n)
                    c = test@k@ci@test.T
                    wick = c[0, 1]*c[2, 3]-c[0, 2]*c[1, 3]+c[0, 3]*c[1, 2]
                    close("three odd hits", read(ket, *test), ket[bra]*wick)
    check("nonzero saturations", {(2, 2), (2, 0), (0, 2)} <= survived)


def symbol(lib):
    gamma = np.array(lib["GAMMA"])
    spin = np.kron(np.eye(2), J)
    axes = np.eye(3)
    # Our Lie generators have [X_i,X_j] = -2 epsilon_ijk X_k.
    color = [-2*np.cross(e, axes).T for e in axes]
    norm = 0
    for rep in range(80):
        k = rng.uniform(-np.pi, np.pi, 4)
        if rep % 2:
            k *= 1.e-4
        d = np.expm1(1j*k)
        sq = np.vdot(d, d).real

        def response(x):
            return np.array([(-x[j].conj()*np.eye(4)
                              + sum(x[i]*gamma[i]@gamma[j] for i in range(4) if i != j))/sq
                             for j in range(4)])
        r = response(d)
        close("exact gradient", -np.einsum("j,jab->ab", d, r), np.eye(4))
        close("spin reality", response(d.conj())@spin, spin@r.conj())
        # H minus a straight path derivative annihilates gradients.
        # Use y=0, x=hat(mu) and chi=0 for the sampled difference.
        mu = rep % 4
        box = np.prod((1.+2.*np.cos(k))/3)
        h = -(np.exp(1j*k[mu])-box)*adj(response(d.conj()))
        path = np.eye(4)[mu, :, None, None]*np.eye(4)
        # Actual centered frame. Average the coordinate paths 0 -> z.
        mean = np.zeros(4, complex)
        for z in product([-1, 0, 1], repeat=4):
            phase = 1.
            for j, step in enumerate(z):
                new = phase*np.exp(1j*step*k[j])
                mean[j] += step*(phase if step > 0 else new)/81
                phase = new
        close("frame change", mean@d, box-1)
        diff = h-path+mean[:, None, None]*np.eye(4)
        close("path gradient", np.einsum("j,jab->ab", d, diff), 0.)
        a = rng.normal(size=4)+1j*rng.normal(size=4)
        curl = np.outer(d, a)-np.outer(a, d)
        close("curl inversion", np.einsum("jab,j->ab", diff, a),
              np.einsum("jab,j->ab", diff, d.conj()@curl/sq))
        direction = k/np.linalg.norm(k)
        leading = 1j*np.einsum("i,iab->ab", direction, gamma)@gamma
        check("leading symbol", np.linalg.norm(r-leading/np.linalg.norm(k)) < 10.)
        cov = sum(np.kron(u@adj(u), c@adj(c)) for u, c in product(leading, color))
        close("logarithmic coefficient", cov, 32*np.eye(12))
        norm += np.trace(cov).real/12
    close("net one-ended residue", norm/160-4., 12.)


def cells():
    # Batched 3^4 cells with different frame rotations, lift signs
    # and a shared success or failure predicate for a whole row.
    eye = np.eye(6)
    m, length = 8, 3**4
    p = left_polar(quaternion(3, 3))
    q = left_polar(quaternion(3, 3))
    a = quaternion(3, 3, m, length)
    b = quaternion(3, 3, m, length)
    g = quaternion(3, 3, m, length)

    def polar(x):
        h = (x@adj(x)).mean(axis=1)
        w, u = np.linalg.eigh(h)
        fac = (u/np.sqrt(w)[:, None, :])@adj(u)
        return fac[:, None]@x

    def value(t):
        raw = eye+t*a+t*t*b
        return polar(raw)
    dt = 3.e-4
    plus, minus = value(dt), value(-dt)
    mean = a.mean(axis=1, keepdims=True)
    y = a-(mean+adj(mean))/2
    close("polar derivative", (plus-minus)/(2*dt), y, 6.e-7)
    second = ((plus+minus-2*eye)/(2*dt**2)).mean(axis=1)
    close("quadratic trace", second+adj(second), -(y@adj(y)).mean(axis=1), 6.e-7)
    close("completion of square", (np.trace(y@g, axis1=-2, axis2=-1).real.sum()
                                   -np.linalg.norm(y)**2/2),
          (np.linalg.norm(g)**2-np.linalg.norm(y-adj(g))**2)/2)
    close("frame covariance", polar(p@(eye+.02*a)@q), p@polar(eye+.02*a)@q)
    t = value(.06)
    t[::2] = p
    t *= rng.choice([-1., 1.], size=(m, length, 1, 1))
    row = 3**(-2.5)*t.transpose(0, 2, 1, 3).reshape(m, 6, -1)
    close("mixed cell norm", row@adj(row), eye/3)
    # Partial reversion on a successful cell would defeat the argument.
    t[1, 0] = p
    check("reject partial fallback", np.linalg.norm((t[1]@adj(t[1])).mean(axis=0)-eye) > 1.e-7)


def products():
    # Right coefficients model a left-equivariant integration map.
    # The reading is x+y@z. Keep the raw contribution of an error
    # separate from the one unit pull-through on the whole input ket.
    eye = np.eye(2)
    for _ in range(24):
        x, y = eye, np.zeros_like(eye)
        z = left_polar(quaternion(1, 1))
        failed_reverse = False
        for j in range(32, 5, -1):
            delta = quaternion(1, 1)/(3+j)
            out = delta+(x-eye)@quaternion(1, 1)/6+y@quaternion(1, 1)/5
            g = out@z
            d = eye+g
            inv = np.linalg.inv(d)
            close("quaternion norm", adj(d)@d, eye*(1+np.trace(g).real+np.linalg.norm(g)**2/2))
            x, y = inv, inv@out
            close("read one", x+y@z, eye)
            close("zero term", x-eye, -y@z)
            failed_reverse |= np.linalg.norm(out@inv-y) > 1.e-6
        check("reject right calibration", failed_reverse)
        saved = []
        for _ in range(6):
            h = x+y@z
            y = (x-h)@quaternion(1, 1)/8+y@quaternion(1, 1)/8
            x = h
            saved.append((x.copy(), y.copy()))
        m = np.linalg.inv(x+y@z)
        close("lower left matching", m@x+m@y@z, eye)
        for raw, inc in saved:
            h = raw+inc@z
            close("two summands", eye-m@raw, eye-m@h+m@(inc@z))
            close("ordinary summand", -m@inc@z, -(m@h-m@raw))


def exponents():
    eta, v = Fraction(1, 32), Fraction(3, 4)
    # Unit powers of L for the lower step, counting the first
    # preimage, both measured edges and at least one free slot
    # for odd parity. Second site is already summed.
    row, column = Fraction(3, 2), Fraction(-5, 2)
    check("one marked index", row-Fraction(3, 2) == 0)
    check("two marked indices", row+column == -1)
    check("strict decay", max(-1+eta+v, -2+eta+v, -eta) < 0)
    for t in range(1, 1025):
        r = t//2
        check("last interval", v*(t-r)-2*eta*r >= Fraction(t, 4))


def aliases(lib):
    for ratio, n in product([3, 5, 7, 9], [2, 4, 8]):
        size = ratio*n
        positive = np.zeros((n, size))
        lifted = np.zeros_like(positive)
        weights = np.ones(1)
        for _ in range(4):
            weights = np.convolve(weights, np.ones(ratio))
        for y in range(n):
            for x, weight in enumerate(weights):
                shift, z = divmod(ratio*y+x-len(weights)//2, size)
                positive[y, z] += weight
                lifted[y, z] += (-1)**shift*weight
        close("row counts", positive.sum(1), ratio**4)
        close("column counts", positive.sum(0), ratio**3)
        check("four-dimensional cost", Fraction(ratio**3, 1)*Fraction(ratio**3, ratio**4)**4
              == Fraction(1, ratio))
        for sign in [-1., 1.]:
            p = sign*np.pi/n
            for j in range(ratio):
                k = (p+2*np.pi*j)/ratio
                h = np.sin(ratio*k/2)/(ratio*np.sin(k/2))
                close("lifted alias", lifted@np.exp(1j*k*np.arange(size))/ratio**4,
                      h**4*np.exp(1j*p*np.arange(n)))
    # Principal transfer on the two four-axis AP momenta. Use the
    # microscopic free centered pair for the incoming test column.
    gamma = np.array(lib["GAMMA"])

    def pair(k):
        b = 3-np.cos(k).sum()
        den = np.sqrt(b*b+np.sin(k)@np.sin(k))+b
        return -1j*np.einsum("i,iab->ab", np.sin(k), gamma)/den

    for ratio in [3, 5]:
        offsets = np.array(list(product(range(ratio), repeat=4)))
        for n in [4, 16, 64]:
            tested = []
            for sign in [1, -1]:
                p = sign*np.full(4, np.pi/n)
                momenta = (p+2*np.pi*offsets)/ratio
                h = np.prod(np.sin(ratio*momenta/2)/(ratio*np.sin(momenta/2)), axis=1)
                full = np.einsum("i,iab->ab", h**8/ratio, np.array([pair(k) for k in momenta]))
                principal = h[0]**8*pair(momenta[0])/ratio
                check("nonprincipal contribution",
                      np.linalg.norm(principal@np.linalg.inv(full)-np.eye(4)) < 10./n**4)
                tested.append(full)
            close("opposite momentum", tested[0]+tested[1], 0.)


def main():
    lib = inputs()
    spectrum(lib)
    exterior()
    symbol(lib)
    cells()
    products()
    exponents()
    aliases(lib)
    for name, count in sorted(stats.items()):
        print(f"{name} {count}")
    print(f"PASS {sum(stats.values())} finite checks")


if __name__ == "__main__":
    main()
