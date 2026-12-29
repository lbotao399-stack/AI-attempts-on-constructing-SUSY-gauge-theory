"""Optional NumPy replay on the adjoint half-overlap with four spin seams.

Uses the gamma and charge convention of check_overlap_antiperiodic_tags_dec25.py.
Small deterministic gauge fixtures exercise the operator identities. There is no
inference on the probability of the fixtures or the continuum estimates.
"""
from collections import Counter
from itertools import product

import numpy as np


seed = np.random.default_rng(718203)
counts = Counter()


def close(name, a, b, *, tol=3e-9):
    if not np.allclose(a, b, rtol=tol, atol=tol):
        raise ArithmeticError((name, np.max(np.abs(a-b))))
    counts[name] += 1


def bound(name, a, b):
    if not np.all(np.isfinite([a, b])) or a > b + 1e-8 * (1+abs(b)):
        raise ArithmeticError((name, a, b))
    counts[name] += 1


def pfaffian(a):
    """Skew Gaussian elimination in the input order with explicit pivot signs."""
    t = a.copy()
    total = 1
    for i in range(0, len(t), 2):
        k = i+1+int(np.argmax(abs(t[i, i+1:])))
        if k != i+1:
            t[[i+1, k]] = t[[k, i+1]]
            t[:, [i+1, k]] = t[:, [k, i+1]]
            total = -total
        pivot = t[i, i+1]
        if pivot == 0:
            return 0
        total *= pivot
        u, v = t[i, i+2:], t[i+1, i+2:]
        t[i+2:, i+2:] -= (np.outer(u, v) - np.outer(v, u)) / pivot
    return total


def adjoint(size, links, key, pauli):
    direction = seed.normal(size=3)
    x, y, z = direction / np.linalg.norm(direction)
    a = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    if links is not None:
        u = np.cos(size/2)*np.eye(2) - 1j*np.sin(size/2)*sum(
            a*b for a, b in zip((x, y, z), pauli))
        links[key] = u
        lifted = np.array([[np.trace(v @ u @ w @ u.conj().T)/2 for w in pauli] for v in pauli])
        close("adjoint lift", lifted, np.eye(3)+np.sin(size)*a+(1-np.cos(size))*(a @ a))
    return np.eye(3) + np.sin(size)*a + (1-np.cos(size))*(a @ a)


def sample(shape, size, links=None):
    sites = tuple(product(*(range(n) for n in shape)))
    lookup = {x: j for j, x in enumerate(sites)}
    # Coordinate order is site, color, spin, including the paired order.
    i2 = np.eye(2)
    pauli = [np.array([[0., 1.], [1., 0.]]), np.array([[0., -1j], [1j, 0.]]),
             np.diag([1., -1.])]
    gammas = [np.kron(-pauli[1], u) for u in pauli] + [np.kron(pauli[0], i2)]
    if links is not None:
        links['spin'] = gammas, pauli
    identity = np.eye(12*len(sites))
    chirality = np.kron(np.eye(3*len(sites)), np.diag([1., 1., -1., -1.]))
    paired = np.kron(np.eye(6*len(sites)), np.array([[0., 1.], [-1., 0.]]))
    wilson = 3 * identity.astype(complex)
    for mu, gamma in enumerate(gammas):
        shift = np.zeros((3*len(sites), 3*len(sites)))
        for n, x in enumerate(sites):
            t = list(x)
            t[mu] = (t[mu]+1) % shape[mu]
            end = lookup[tuple(t)]
            seam = 1 if t[mu] else -1
            shift[3*n:3*n+3, 3*end:3*end+3] = seam * adjoint(size, links, (n, mu), pauli)
        close("thermal shift", shift.T @ shift, np.eye(len(shift)))
        wilson -= (np.kron(shift+shift.T, np.eye(4)) - np.kron(shift-shift.T, gamma))/2
    h = chirality @ wilson
    close("Wilson", h, h.conj().T)
    e, v = np.linalg.eigh(h)
    bound("sign gap", 0.5, np.min(np.abs(e)))
    d = (identity + chirality @ ((v * np.sign(e)) @ v.conj().T))/2
    charge = -paired @ chirality
    close("charge", charge @ d, -(charge @ d).T)
    close("chiral", chirality @ d @ chirality, d.conj().T)
    close("quaternionic", paired @ d.conj(), d @ paired)
    close("circle", (d+d.conj().T)/2, d.conj().T @ d)
    return d, paired, charge, chirality


def basis(d):
    values, unitary = np.linalg.eigh(d.conj().T @ d)
    pieces = []
    lo = 0
    for hi in range(1, len(d)+1):
        if hi == len(d) or values[hi]-values[lo] > 3e-11:
            u = unitary[:, lo:hi]
            bound("whole blocks", (hi-lo) % 4, 0)
            pieces.append((float(np.mean(values[lo:hi])), u))
            lo = hi
    close("resolution", sum(v @ v.conj().T for _, v in pieces), np.eye(len(d)))
    return pieces


def word_tests(d, J, C, chir, m, blocks):
    eye = np.eye(len(d))
    dm = d + m*(eye-d)
    kinv = np.linalg.inv(dm)
    k = (eye-d) @ kinv
    invc = -C
    close("bare inverse", kinv, eye+(1-m)*k)
    close("real identity", (k+k.conj().T)/2, m*k @ k.conj().T)
    close("centered skew", k @ invc, -(k @ invc).T)
    pf = pfaffian(C @ dm) / pfaffian(C)
    spectral = np.prod([(t+m*m*(1-t))**(u.shape[1]//4) for t, u in blocks])
    close("oriented Pfaffian ratio", pf/spectral, 1)
    # Generic complex chiral rows of both signs.
    f = seed.normal(size=(8, len(d))) + 1j*seed.normal(size=(8, len(d)))
    signs = np.array([1, -1, 1, 1, -1, 1, -1, -1])
    f *= (np.diag(chir)[None, :] == signs[:, None])
    f /= np.linalg.norm(f, axis=1)[:, None]
    partner = f.conj() @ J
    cost = m*np.linalg.norm(f @ k, axis=1)**2
    close("paired reading", np.diag(f @ k @ invc @ partner.T)*signs, cost)
    kernel = k @ invc @ f.T
    right = invc @ f.T
    ac, gc, heights = [], [], []
    for t, u in blocks:
        height = np.sqrt(t+m*m*(1-t))
        close("height", dm.conj().T @ (dm @ u), height**2 * u)
        close("paired projector", u @ (u.conj().T @ right), invc @ (f @ u @ u.conj().T).T)
        ac.append(f @ u @ (u.conj().T @ kernel))
        gc.append(f @ u @ (u.conj().T @ right))
        heights.append(height)
    ac, gc, heights = np.array(ac), np.array(gc), np.array(heights)
    close("full centered sum", np.sum(ac, axis=0), f @ kernel)
    close("full raw sum", np.sum(gc+(1-m)*ac, axis=0), f @ kinv @ invc @ f.T)
    close("skew heights", ac, -ac.transpose(0, 2, 1))
    for i, j in product(range(len(f)), repeat=2):
        bound("sharp", np.abs(ac[:, i, j]).sum(), np.sqrt(max(0., cost[i])/m))
        bound("contact", np.abs(gc[:, i, j]).sum(), 1.)
        for cut in (0.25, np.median(heights), np.max(heights)):
            bound("high", np.abs(ac[heights >= cut, i, j]).sum(), 1./cut)
    # Coincident and distinct equation, raw and centered rows.
    e = (2*f[1:5] + partner[:4]) / 3
    rows = np.vstack([e @ dm, f])
    matrix = rows @ (kinv @ invc) @ rows.T
    eq = e @ dm @ invc @ e.T
    matrix[:4, :4] -= eq
    close("corrected self", matrix[:4, :4], 0)
    close("mixed", matrix[:4, 4:], e @ invc @ f.T)
    # Saturate the four incident equations before filtering anything.
    raw = np.sum(gc+(1-m)*ac, axis=0)
    expected = np.block([[np.zeros_like(eq), e @ invc @ f.T],
                         [f @ invc @ e.T, raw]])
    close("degree twelve contact", pfaffian(matrix), pfaffian(expected))
    for color in (0, 1):
        joint = gc*color + (1-m)*ac
        mask = (seed.random(len(blocks)) > .4)
        full = joint.sum(axis=0)
        low = joint[mask].sum(axis=0)
        high = joint[~mask].sum(axis=0)
        # Independent high coefficients obtained by recursive Pfaffian expansion.
        def polynomial(indices):
            if not indices:
                return np.array([1.+0j])
            result = np.zeros(1+len(indices)//2, complex)
            for j, partner_index in enumerate(indices[1:], start=1):
                rest = polynomial(indices[1:j]+indices[j+1:])
                term = (-1)**(j+1)*rest
                result[:-1] += low[indices[0], partner_index]*term
                result[1:] += high[indices[0], partner_index]*term
            return result
        for r in (4, 6, 8):
            poly = polynomial(list(range(r)))
            close("high/low identity", poly.sum(), pfaffian(full[:r, :r]))
            close("all low", poly[0], pfaffian(low[:r, :r]))
            close("all high", poly[-1], pfaffian(high[:r, :r]))


def rows(shape, links, gammas, pauli):
    """Clover and all four current rows on each site, with a fixed slot order."""
    sites = tuple(product(*(range(n) for n in shape)))
    lookup = {x: j for j, x in enumerate(sites)}
    result = []
    for site in sites:
        def step(path):
            q = list(site)
            u = np.eye(2, dtype=complex)
            for mu, sign in path:
                if sign == -1:
                    q[mu] = (q[mu] - 1) % shape[mu]
                v = links[lookup[tuple(q)], mu]
                u = u @ (v if sign == 1 else v.conj().T)
                if sign == 1:
                    q[mu] = (q[mu]+1) % shape[mu]
            if tuple(q) != site:
                raise ValueError(path)
            return u
        field = np.zeros((4, 4, 3))
        for mu in range(4):
            for nu in range(mu+1, 4):
                path = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
                leaves = [step(path[i:] + path[:i]) for i in range(4)]
                f = sum(u-u.conj().T for u in leaves)/8
                v = np.array([(1j*np.trace(s@f)).real for s in pauli])
                close("color basis", sum(-.5j*r*s for r, s in zip(v, pauli)), f)
                field[mu, nu], field[nu, mu] = v, -v
        def clover(a):
            return sum(field[i, j, a] * (gammas[i] @ gammas[j])
                       for i in range(4) for j in range(i+1, 4))
        chi = np.hstack([clover(a) for a in range(3)])
        out = [chi]
        for mu in range(4):
            s = np.hstack([clover(a) @ gammas[mu] for a in range(3)])
            t = np.hstack([sum(field[mu, j, a]*gammas[j] for j in range(4)) for a in range(3)])
            close("Clifford S", s, gammas[mu] @ chi - 2*t)
            out.extend([s, t])
        result.append(np.array(out))
    return sites, lookup, result


def ward_test():
    """A finite positive mixture of translated gauge orbits, not a sample from the action."""
    shape = (2, 2, 2, 6)
    mass = 1/4096
    # Only separations with no incident unit contact, even after differencing.
    displacements = [(0, 0, 0, 2), (1, 0, 0, 2)]
    f = {displacements[0]: 3., displacements[1]: 1.}
    records = []
    for strength in (.009, .027, .049):
        links = {}
        d, _, charge, _ = sample(shape, strength, links)
        gammas, pauli = links.pop("spin")
        sites, lookup, stencils = rows(shape, links, gammas, pauli)
        c4 = charge[:4, :4]
        tests = np.stack([c4, c4 @ gammas[-1]])
        identity = np.eye(len(d))
        def read(kernel):
            def shift(x, mu, k):
                return tuple(r+k if j == mu else r for j, r in enumerate(x))
            def entry(origin, disp):
                x = tuple(k+j for k, j in zip(origin, disp))
                p = tuple(k % n for k, n in zip(x, shape))
                i, j = lookup[p], lookup[origin]
                seam = (-1)**sum(k//n for k, n in zip(x, shape))
                if i == j:
                    raise ValueError("incident contact")
                v = kernel[12*i:12*i+12, 12*j:12*j+12]
                return -seam * (stencils[i] @ v @ stencils[j][0].T)
            relative = set(f)
            for x in f:
                for mu in range(4):
                    relative.update([shift(x, mu, s) for s in (-1, 1)])
            # Sum over the entire translation orbit. The Pfaffian is constant on it.
            graph = {x: sum(entry(y, x) for y in sites)/len(sites) for x in relative}
            chi = sum(f[x]*graph[x][0] for x in f)
            div = sum((f[x]/2)*(graph[shift(x, mu, 1)]-graph[shift(x, mu, -1)])[1+2*mu:3+2*mu]
                      for x in f for mu in range(4))
            adj = sum(((f.get(shift(x, mu, -1), 0)-f.get(shift(x, mu, 1), 0))/2)
                      *graph[x][1+2*mu:3+2*mu] for x in relative for mu in range(4))
            close("summation by parts", 1e8*div, 1e8*adj, tol=3e-8)
            return np.einsum("aij,bji->ba", tests, np.stack([chi, *div]))
        values = []
        for m in (0., mass, mass/2, mass/4):
            matrix = d + m*(identity-d)
            pf = pfaffian(charge @ matrix)
            bound("positive weight", 0., pf.real)
            close("real weight", pf/pf.real, 1.)
            inv = np.linalg.inv(matrix)
            val = read(inv @ charge.T)
            centered = read((1-m)*(identity-d) @ inv @ charge.T)
            close("centered Ward", 1e8*val, 1e8*centered, tol=3e-8)
            if m == 0:
                close("zero by charge", 1e8*val[[0, 1, 2], [0, 1, 1]], np.zeros(3), tol=2e-6)
                slope = read(-inv @ (identity-d) @ inv @ charge.T)
                logpf = np.trace(inv @ (identity-d))/2
            values.append((pf.real, val))
        records.append((values, slope, logpf))

    def combine(j):
        weights, rr = zip(*(r[0][j] for r in records))
        return sum(w*x for w, x in zip(weights, rr))/sum(weights)
    def det(c, t):
        return c[0]*t[1]-c[1]*t[0]
    def fit(data):
        c, s, t = data
        delta = det(c, t)
        if abs(delta) <= 1e-4*np.linalg.norm(c)*np.linalg.norm(t):
            raise ValueError("unresolved finite margin")
        m = -det(s, t)/delta
        A = det(s, c)/delta
        close("joint mass fit", 1e8*(s+A*t+m*c), np.zeros(2), tol=2e-6)
        return m
    c0, s0, t0 = base = combine(0)
    close("massless fit", fit(base), 0., tol=1e-9)
    weights = [r[0][0][0] for r in records]
    dc, ds, dt = sum(w*(slope+lp*(values[0][1]-base))
                    for w, (values, slope, lp) in zip(weights, records))/sum(weights)
    slope = -(det(ds, t0)+det(s0, dt))/det(c0, t0)
    if abs(slope) < 1e-6:
        raise ValueError("unresolved derivative")
    diffs = [fit(combine(i))/(mass*2**(1-i)) for i in range(1, 4)]
    close("Ward quotient derivative", (4*diffs[2]-diffs[1])/3, slope, tol=2e-6)
    print("Ward finite mixture", len(records), "orbits", "slope", round(abs(slope), 6))


def main():
    multiplicities = []
    for shape, size in [((2, 2, 2, 2), 0.), ((2, 2, 2, 2), .003),
                        ((2, 2, 2, 4), .006)]:
        d, paired, charge, chi = sample(shape, size)
        blocks = basis(d)
        multiplicities.append(len(blocks))
        for mass in (1/1024, .025, .37):
            word_tests(d, paired, charge, chi, mass, blocks)
    if multiplicities[0] != 1 or min(multiplicities[1:]) < 30:
        raise ValueError(multiplicities)
    ward_test()
    print("PASS", sum(counts.values()), "small lattice checks", multiplicities, dict(counts))


if __name__ == "__main__":
    main()
