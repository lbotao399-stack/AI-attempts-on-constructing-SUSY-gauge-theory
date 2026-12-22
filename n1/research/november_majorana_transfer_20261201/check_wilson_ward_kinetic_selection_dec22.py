"""Exact finite Wilson matrix tests on a thermal 3^4 lattice.

OpenAI Codex GPT-6 /root under Li Botao. The 3^4 test has a full
r=2 tent and distinct signed neighbors. Longer filter paths can
wrap and this fixture tests algebra only. The proof of the limiting
law instead requires a lifted box and the measured patch theorem.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import numpy as np
from scipy import sparse as sp

checks = 0
prime = 65537
half = pow(2, -1, prime)
imag = 256
rng = np.random.default_rng(22122605)


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def reduce_mod(a):
    if sp.issparse(a):
        b = a.tocsr(copy=True)
        b.sum_duplicates()
        b.data %= prime
        b.eliminate_zeros()
        return b
    return a % prime


def equal(a, b):
    z = reduce_mod(a - b)
    if sp.issparse(z):
        check(z.nnz == 0)
    else:
        check(not np.any(z))


def mm(*arrays):
    # Products always reduce operands first. Even a dense row has
    # at most 972 terms, each no larger than (prime-1)^2.
    y = reduce_mod(arrays[0])
    for x in arrays[1:]:
        y = reduce_mod(y @ reduce_mod(x))
    return y


def tensor(a, b):
    return sp.kron(a, b, format="csr")


def unit(n):
    return np.eye(n, dtype=np.int64)


def rotation():
    q = rng.integers(-8, 9, size=4)
    norm = int(q @ q)
    check(norm != 0)
    a, b, c = q[1:]
    cross = np.array([[0, -c, b], [c, 0, -a], [-b, a, 0]])
    r = (2 * q[0] ** 2 - norm) * unit(3) + 2 * np.outer(q[1:], q[1:]) + 2 * q[0] * cross
    r = (pow(norm, -1, prime) * r) % prime
    equal(mm(r.T, r), unit(3))
    return r


eps = np.array([[0, 1], [-1, 0]], dtype=np.int64)
swap = np.array([[0, 1], [1, 0]], dtype=np.int64)
z = np.diag([1, -1]).astype(np.int64)
charge = np.kron(swap, eps)


def spin(i):
    return [np.kron(z, unit(2))] + [
        (i * np.kron(eps, a)) % prime for a in (swap, -i * eps, z)
    ]


sites = list(product(range(3), repeat=4))
v = len(sites)
size = 12 * v
one = sp.eye(size, dtype=np.int64, format="csr")
axes = range(4)
s0 = (0, 0, 0, 0)


def move(site, mu, step=1):
    dest = list(site)
    dest[mu] = (site[mu] + step) % 3
    return tuple(dest)


links = {(site, mu): rotation() for site in sites for mu in axes}
for site in sites:
    if site[0] == 2:
        links[site, 0] *= -1  # antiperiodic seam


def shift(mu):
    data = np.zeros((v, 3, v, 3), dtype=np.int64)
    for i, site in enumerate(sites):
        data[i, :, sites.index(move(site, mu)), :] = links[site, mu]
    s = sp.csr_matrix(data.reshape(3 * v, 3 * v)).tocoo()

    def ind(x, k):
        return x // 3 * 12 + 3 * k + x % 3

    return sum(
        sp.csr_matrix((s.data, (ind(s.row, k), ind(s.col, k))), shape=(size, size))
        for k in axes
    )


hops = [shift(mu) for mu in axes]
for hop in hops:
    equal(mm(hop, hop.T), one)
check(reduce_mod(mm(hops[1], hops[2]) - mm(hops[2], hops[1])).nnz > 0)


def lift(a):
    return tensor(sp.eye(v, dtype=np.int64), np.kron(a, unit(3)))


gamma = spin(imag)
g5 = mm(*gamma)
j0 = np.kron(mm(charge, g5), unit(3))
j = lift(mm(charge, g5))
grad = [reduce_mod(half * (s - s.T)) for s in hops]
rmu = [reduce_mod(one - half * (s + s.T)) for s in hops]
r = reduce_mod(sum(rmu))


def hermitian(gammas):
    k = sum(mm(lift(g), a) for g, a in zip(gammas, grad))
    return mm(lift(mm(*gammas)), r + k), reduce_mod(k)


h, k = hermitian(gamma)
hc, _ = hermitian(spin(-imag))
equal(h, hc.T)
equal(mm(h.T, j), mm(j, h))
full = 2 * r + mm(r, k) - mm(k, r)
for mu, nu in combinations(axes, 2):
    full += mm(rmu[mu], rmu[nu]) + mm(rmu[nu], rmu[mu])
    comm = mm(grad[mu], grad[nu]) - mm(grad[nu], grad[mu])
    full -= mm(lift(mm(gamma[mu], gamma[nu])), comm)
equal(mm(h, h), full)
m = 7
hm = h + m * lift(g5)
equal(mm(hm, hm), full + 2 * m * r + m * m * one)
equal(
    (1 + m) * (m * one + r) - half * mm(hm, hm),
    (m + half * m * m) * one + r - half * full,
)


def tent(x):
    a = [prod(1 if t == u else half for t, u in zip(x, y)) % prime for y in sites]
    return sp.diags(np.repeat(a, 12), dtype=np.int64, format="csr")


def localized(a):
    bond = sum(mm(s.T - one, a, s - one) for t in hops for s in (t, t.T))
    return reduce_mod(half * half * bond - half * mm(h, a, h))


partition = sum(tent(x) for x in sites)
equal(partition, 16 * one)
equal(localized(partition), 16 * (r - half * mm(h, h)))
y = localized(tent(s0))
equal(mm(y.T, j), mm(j, y))
equal(y[:12, :12].toarray(), -6 * unit(12))


def transport(site):
    p = s0
    b = unit(3)
    for mu, x in enumerate(site):
        if x == 1:
            b = mm(links[p, mu].T, b)
            p = move(p, mu)
        if x == 2:
            p = move(p, mu, -1)
            b = mm(links[p, mu], b)
    check(p == site)
    return np.kron(unit(4), b)


psi = psic = np.vstack([transport(x) for x in sites])
for _ in range(4):
    psi = (psi - pow(64, -1, prime) * mm(h, h, psi)) % prime
    psic = (psic - pow(64, -1, prime) * mm(hc, hc, psic)) % prime
face = mm(hops[1], hops[2], hops[1].T, hops[2].T)[:12, :12].toarray()
d = np.zeros_like(psi)
d[:12] = face - unit(12)
check(np.any(mm(d.T, d)))
selector = unit(size)[:12]
test = rng.integers(-5, 6, size=(size, 7))
responses = []
for u in (0, half, 1):
    p = (psi + u * d) % prime
    pc = (psic + u * d) % prime
    equal(mm(p.T, j), mm(j0, pc.T))
    contracted = mm(pc.T, y, p)
    responses.append(contracted)
    equal(mm(j0, contracted).T, -mm(j0, contracted))
    root = mm(selector, test)
    diff = (test - mm(p, root)) % prime
    direct = mm(test.T, j, y, test) - mm(root.T, j0, contracted, root)
    cross = mm(root.T, j0, pc.T, y, diff)
    equal(direct, cross - cross.T + mm(diff.T, j, y, diff))
equal(2 * (responses[0] - 2 * responses[1] + responses[2]), -6 * mm(d.T, d))


# Selection geometry with exact arithmetic, without a continuum-limit claim.
for n in (36, 39, 99, 300, 10**4, 10**6, 10**12):
    volume = n**4
    check(2 * volume**3 * F(1, n**40) + F(3, n**40) < F(1, 2 * n**22))
    check(F(108 * volume, n**6) < F(1, 3))
    # For a product of M factors of size at most 1+h from 1 in
    # modulus of the increment, (1+h)^M-1 <= M h / (1-M h).
    ratio = F(108 * volume, n**6)
    check(ratio / (1 - ratio) < F(1, 2))
    check(F(1, n**46) / (F(3, 4 * n**40) - F(1, n**46)) <= F(2, n**6))
    check(54 * 4 * n**4 * n * F(1, n**10) == F(216, n**5))
    for radius in (2, 7, 11):
        for linear, offset in product(range(-4, 5), range(-4, 5)):

            def q(a):
                return F(offset) + linear * a - 6 * a * a / radius**4

            zero, middle, end = [q(a) for a in (F(0), F(1, 2), F(1))]
            check(2 * (zero - 2 * middle + end) == -F(6, radius**4))
            check(
                max(zero, middle, end) - min(zero, middle, end) >= F(3, 2 * radius**4)
            )
# A weaker summable majorant 216 N^-5 suffices for the tail test.
check(F(54, 35**4) < F(1, 2))
print(f"PASS {checks} modular matrix or exact arithmetic assertions")
