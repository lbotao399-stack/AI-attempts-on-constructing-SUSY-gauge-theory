"""The contact of two slots on the small torus: is it the same as on the large one, also at the flux seam?

    python3 -I -B check_seam_contact.py        (NumPy, a few seconds)

The definitions are those of LatticeGap/Xi/Ensemble.lean (`seamLink`, `shift`, `overlap`, `twist`, `lift`, `down`).
A. For random links on 2^4 and 3^4 with one unit of flux and periodic spin, the inverse overlap operator is 1 plus a part
   that anticommutes with gamma_5. So the contact is the identity at one site, as on the torus A.
B. On 5^4, the slots of (D_mu D_nu X)(D_nu D_mu X) are read on the cover and folded to the period. Their contact equals the closed loops
   of the lifted links, at sites on and off the seam, and equals the contact on a torus of side 7 with periodic links
   and antiperiodic spin that has the same links near the site.
"""
import itertools, sys
import numpy as np

rng = np.random.default_rng(20261230)
S = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
I2 = np.eye(2)
OM = [1j * S[0], 1j * S[1], I2.astype(complex), I2.astype(complex)]
G = [np.kron(S[1], s) for s in S] + [np.kron(S[0], I2)]      # four Hermitian gamma matrices
G5 = G[0] @ G[1] @ G[2] @ G[3]
count = 0


def ok(x, tol, what):
    global count
    count += 1
    if not x <= tol:
        sys.exit(f"FAIL {what}: {x}")


def su2(k):
    q = rng.normal(size=(k, 4))
    q /= np.linalg.norm(q, axis=1)[:, None]
    return q[:, 0, None, None] * I2 + 1j * np.einsum("ka,aij->kij", q[:, 1:], S)


def ad(u):
    return 0.5 * np.einsum("aij,jk,bkl,li->ab", S, u, S, u.conj().T).real


def step(x, mu, e, n):
    y = list(x)
    y[mu] = (y[mu] + e) % n
    return tuple(y)


for m in range(4):
    for k in range(4):
        ok(abs(G[m] @ G[k] + G[k] @ G[m] - 2 * (m == k) * np.eye(4)).max(), 1e-14, "gamma")

# A. the overlap operator of the small torus
for n in (2, 3):
    sites = list(itertools.product(range(n), repeat=4))
    num = {x: i for i, x in enumerate(sites)}
    V = len(sites)
    g5 = np.kron(np.eye(V), np.kron(G5, np.eye(3)))
    U = su2(4 * V).reshape(V, 4, 2, 2)
    H = -np.eye(12 * V, dtype=complex)
    for mu in range(4):
        T = np.zeros((V, 3, V, 3))
        for x in sites:
            link = U[num[x], mu] @ OM[mu] if x[mu] == n - 1 else U[num[x], mu]
            T[num[x], :, num[step(x, mu, 1, n)], :] = ad(link)
        up = np.einsum("xayb,st->xsaytb", T, np.eye(4)).reshape(12 * V, 12 * V)
        gm = np.kron(np.eye(V), np.kron(G[mu], np.eye(3)))
        H += np.eye(12 * V) - (up + up.T) / 2 + gm @ (up - up.T) / 2
    H = g5 @ H
    ok(abs(H - H.conj().T).max(), 1e-12, "Hermitian")
    w, v = np.linalg.eigh(H)
    D = (np.eye(12 * V) + g5 @ (v * np.sign(w)) @ v.conj().T) / 2
    low = np.linalg.svd(D, compute_uv=False)[-1]
    if low < 1e-6:
        sys.exit("FAIL: zero mode for this seed")
    inv = np.linalg.inv(D)
    ok(abs(g5 @ inv @ g5 + inv - 2 * np.eye(12 * V)).max(), 1e-9 / low, "contact")

# B. two slots of dimension 7 in all, at the seam
n, NA = 5, 7


def twist(y):
    return (OM[1] if y[1] >= n else I2) @ (OM[0] if y[0] >= n else I2)


U = su2(4 * n ** 4).reshape(n, n, n, n, 4, 2, 2)


def lifted(y, mu):
    y = tuple(c % (2 * n) for c in y)
    t = twist(y)
    return t @ U[tuple(c % n for c in y)][mu] @ t.conj().T


def row(link, x, dirs, size, seam):
    """D_dirs X at x as {site: 3x3}; `seam` is the sign of the spin at the end of the box."""
    r = {x: np.eye(3)}
    for mu in dirs:
        s = {}
        for y, m in r.items():
            f, b = step(y, mu, 1, size), step(y, mu, -1, size)
            s[f] = s.get(f, 0) + 0.5 * (seam if f[mu] == 0 else 1) * m @ ad(link(y, mu))
            s[b] = s.get(b, 0) - 0.5 * (seam if y[mu] == 0 else 1) * m @ ad(link(b, mu)).T
        r = s
    return r


def contact(r1, r2):
    return sum(np.trace(r1[y] @ r2[y].T) for y in r1 if y in r2)


def loops(link, x, mu, nu, size):
    tot = 0
    for e, f in itertools.product((1, -1), repeat=2):
        u = np.eye(3)
        y = x
        for d, s in ((mu, e), (nu, f), (mu, -e), (nu, -f)):
            z = step(y, d, s, size)
            u = u @ (ad(link(y, d)) if s == 1 else ad(link(z, d)).T)
            y = z
        tot += np.trace(u)
    return tot / 16


seen = []
for x in [(0, 0, 0, 0), (4, 4, 4, 4), (4, 4, 1, 2), (5, 5, 0, 0), (9, 9, 3, 3), (4, 9, 2, 2), (2, 2, 2, 2), (9, 0, 4, 4)]:
    for mu, nu in itertools.permutations(range(4), 2):
        r1, r2 = (row(lifted, x, d, 2 * n, 1) for d in ((mu, nu), (nu, mu)))
        folded = []
        for r in (r1, r2):
            s = {}
            for y, m in r.items():
                z = tuple(c % n for c in y)
                s[z] = s.get(z, 0) + m @ ad(twist(y))
            folded.append(s)
        small = contact(*folded)
        # the same links near the site, in the corner of a larger torus with antiperiodic spin
        o = (6, 6, 6, 6)

        def large(z, d):
            return lifted(tuple(a + (b - c + 3) % NA - 3 for a, b, c in zip(x, z, o)), d)

        big = contact(row(large, o, (mu, nu), NA, -1), row(large, o, (nu, mu), NA, -1))
        ok(abs(small - loops(lifted, x, mu, nu, 2 * n)), 1e-12, "loops")
        ok(abs(small - big), 1e-12, "two tori")
        seen.append(small)
ok(-np.std(seen), -1e-2, "the contact depends on the links")
print(f"PASS {count} checks. The contact lies between {min(seen):.3f} and {max(seen):.3f} (3/4 at identity).")
