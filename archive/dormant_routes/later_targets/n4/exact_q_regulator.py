"""Checks for the Q-exact flat-direction regulator of the A4* lattice action (Claude).

1. Exact noncommutative-word algebra: gauge BRST s and scalar supercharge Q on all
   27 field types and the ghost: s^2 = 0, Q^2 = 0, sQ + Qs = 0, and each Q-image is
   independent of its own field (zero divergence).
2. Numerical identities on periodic lattices with random complex links:
   sum_n Tr Dbar^(-)_a U_a(n) = 0, Hermiticity of X_n, sum_n Tr X_n = kappa(|U|^2 - 5NV),
   and S_B >= kappa^2 (|U|^2 - 5NV)^2 / (4 lambda V); zero-action vacua.
3. Gauge Berezinian of the fermions on the periodic lattice equals one.
"""

from collections import Counter
from itertools import combinations, product

import numpy as np

STEPS = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, -1, -1, -1))
ORIGIN = (0, 0, 0, 0)
ODD = {"psi", "chi", "eta", "c"}


def move(site, *directions):
    return tuple(x + sum(STEPS[d][k] for d in directions) for k, x in enumerate(site))


def letter(name, directions, site):
    return (name, tuple(directions), tuple(site))


def ends(l):
    name, dirs, site = l
    if name in ("U", "psi"):
        return site, move(site, *dirs)
    if name == "Ubar":
        return move(site, *dirs), site
    if name == "chi":
        return move(site, *dirs), site
    return site, site


def parity(l):
    return 1 if l[0] in ODD else 0


def word_parity(word):
    return sum(parity(l) for l in word) % 2


def check_word(word):
    e = [ends(l) for l in word]
    assert all(a[1] == b[0] for a, b in zip(e, e[1:])), word


def apply(derivation, odd, combination):
    """Graded derivation on a linear combination {word: coefficient}."""
    out = Counter()
    for word, coefficient in combination.items():
        sign = 1
        for j, l in enumerate(word):
            for c2, image in derivation(l):
                out[word[:j] + image + word[j + 1:]] += sign * coefficient * c2
            if odd and parity(l):
                sign = -sign
    return Counter({w: c for w, c in out.items() if c})


def Q(l):
    name, dirs, site = l
    if name == "U":
        return [(1, (letter("psi", dirs, site),))]
    if name == "eta":
        return [(1, (letter("d", (), site),))]
    if name == "chi":
        i, j = dirs
        # Q chi_ij(n) = -Fbar_ij(n) = Ubar_j(n+e_i) Ubar_i(n) - Ubar_i(n+e_j) Ubar_j(n)
        return [(1, (letter("Ubar", (j,), move(site, i)), letter("Ubar", (i,), site))),
                (-1, (letter("Ubar", (i,), move(site, j)), letter("Ubar", (j,), site)))]
    return []


def s(l):
    name, dirs, site = l
    if name == "c":
        # With s Phi = c(x) Phi -+ Phi c(y), nilpotence fixes s c = + c c.
        return [(1, (l, l))]
    x, y = ends(l)
    sign = -1 if parity(l) == 0 else 1
    return [(1, (letter("c", (), x), l)), (sign, (l, letter("c", (), y)))]


def all_letters():
    fields = [letter(n, (i,), ORIGIN) for n in ("U", "psi", "Ubar") for i in range(5)]
    fields += [letter("chi", (i, j), ORIGIN) for i, j in combinations(range(5), 2)]
    fields += [letter("eta", (), ORIGIN), letter("d", (), ORIGIN)]
    return fields, letter("c", (), ORIGIN)


def check_algebra():
    fields, ghost = all_letters()
    assert len(fields) == 27
    for l in fields + [ghost]:
        start = Counter({(l,): 1})
        for name, d in (("Q", Q), ("s", s)):
            once = apply(d, True, start)
            for w in once:
                check_word(w)
                assert ends(w[0])[0] == ends(l)[0] and ends(w[-1])[1] == ends(l)[1]
            assert not apply(d, True, once), (name, l)
        mixed = apply(s, True, apply(Q, True, start)) + apply(Q, True, apply(s, True, start))
        total = Counter()
        for w, c in apply(s, True, apply(Q, True, start)).items():
            total[w] += c
        for w, c in apply(Q, True, apply(s, True, start)).items():
            total[w] += c
        assert not any(total.values()), l
        for _, image in Q(l):
            assert l not in image
    # Deformation: Q(U_a(n) Ubar_a(n)) = psi_a(n) Ubar_a(n), a closed site word.
    for a in range(5):
        w = Counter({(letter("U", (a,), ORIGIN), letter("Ubar", (a,), ORIGIN)): 1})
        image = apply(Q, True, w)
        assert image == Counter({(letter("psi", (a,), ORIGIN), letter("Ubar", (a,), ORIGIN)): 1})
        check_word(next(iter(image)))
    return len(fields) + 1


# ------------------------------------------------------------------ numerical identities

def shifted(field, step):
    """field(n + step) on the periodic lattice."""
    return np.roll(field, shift=tuple(-x for x in step), axis=(0, 1, 2, 3))


def dagger(m):
    return np.conj(np.swapaxes(m, -1, -2))


def bosonic(links, kappa, lam, matrix_version=False):
    n_colour = links.shape[-1]
    eye = np.eye(n_colour)
    dbar_u = sum(links[a] @ dagger(links[a]) - shifted(dagger(links[a]) @ links[a], tuple(-x for x in STEPS[a]))
                 for a in range(5))
    if matrix_version:
        o = sum(links[a] @ dagger(links[a]) - eye for a in range(5))
    else:
        norms = np.einsum("...ij,...ij->...", links, np.conj(links)).real  # Tr U Ubar per link
        o = (norms.sum(axis=0) / n_colour - 5)[..., None, None] * eye
    x = dbar_u + kappa * o
    f2 = 0.0
    for a in range(5):
        for b in range(5):
            if a == b:
                continue
            f = links[a] @ shifted(links[b], STEPS[a]) - links[b] @ shifted(links[a], STEPS[b])
            f2 += float(np.sum(np.abs(f) ** 2))
    trx2 = np.einsum("...ij,...ji->...", x, x).sum()
    s_b = n_colour / (2 * lam) * (f2 + 0.5 * trx2.real)
    return dbar_u, x, s_b, trx2


def check_identities(seed=3, size=2, n_colour=2, kappa=0.7, lam=1.3):
    rng = np.random.default_rng(seed)
    volume = size**4
    worst_ratio = np.inf
    for scale in (0.05, 0.5, 1.0, 1.7, 4.0, 20.0):
        for matrix_version in (False, True):
            links = scale * (rng.normal(size=(5, size, size, size, size, n_colour, n_colour))
                             + 1j * rng.normal(size=(5, size, size, size, size, n_colour, n_colour)))
            dbar_u, x, s_b, trx2 = bosonic(links, kappa, lam, matrix_version)
            norm2 = float(np.sum(np.abs(links) ** 2))
            assert abs(np.trace(dbar_u, axis1=-2, axis2=-1).sum()) < 1e-9 * (1 + norm2)
            assert np.allclose(x, dagger(x), atol=1e-9 * (1 + norm2))
            assert abs(trx2.imag) < 1e-8 * (1 + norm2**2)
            total_trace = np.trace(x, axis1=-2, axis2=-1).sum().real
            assert abs(total_trace - kappa * (norm2 - 5 * n_colour * volume)) < 1e-8 * (1 + norm2)
            bound = kappa**2 * (norm2 - 5 * n_colour * volume) ** 2 / (4 * lam * volume)
            assert s_b >= bound - 1e-9 * (1 + bound)
            if bound > 0:
                worst_ratio = min(worst_ratio, s_b / bound)
    return worst_ratio


def check_vacua(size=2, n_colour=3, kappa=0.7, lam=1.3):
    rng = np.random.default_rng(5)
    shape = (5, size, size, size, size, n_colour, n_colour)
    identity = np.broadcast_to(np.eye(n_colour), shape).copy()
    assert abs(bosonic(identity, kappa, lam)[2]) < 1e-12
    # Constant commuting normal links: zero action iff sum_a |u_a^i|^2 = 5 (matrix version)
    # or sum_{a,i} |u_a^i|^2 = 5N (trace version).
    raw = rng.normal(size=(5, n_colour)) + 1j * rng.normal(size=(5, n_colour))
    raw *= np.sqrt(5 / np.sum(np.abs(raw) ** 2, axis=0))
    diagonal = np.zeros(shape, dtype=complex)
    for a in range(5):
        diagonal[a] = np.diag(raw[a])
    for matrix_version in (False, True):
        assert abs(bosonic(diagonal, kappa, lam, matrix_version)[2]) < 1e-10
    # The same configuration rescaled leaves the vacuum set.
    assert bosonic(1.5 * diagonal, kappa, lam)[2] > 1e-3


def check_berezinian(size=3, n_colour=3, seed=9):
    rng = np.random.default_rng(seed)
    q, _ = np.linalg.qr(rng.normal(size=(size,) * 4 + (n_colour, n_colour))
                        + 1j * rng.normal(size=(size,) * 4 + (n_colour, n_colour)))
    det = np.linalg.det(q)
    factor = 1.0 + 0j
    for a in range(5):  # psi_a(n): G(n) psi G(n+e_a)^{-1}
        factor *= np.prod(det ** (-n_colour) * shifted(det, STEPS[a]) ** n_colour)
    for a, b in combinations(range(5), 2):  # chi_ab(n): G(n+e_a+e_b) chi G(n)^{-1}
        factor *= np.prod(shifted(det, move(ORIGIN, a, b)) ** (-n_colour) * det ** n_colour)
    return abs(factor - 1)


if __name__ == "__main__":
    print("s^2 = Q^2 = sQ + Qs = 0 and div Q = 0 on", check_algebra(), "letter types (27 fields and the ghost)")
    ratio = check_identities()
    print(f"Random links on 2^4, N = 2: telescoping, Hermitian X_n, trace sum and S_B >= bound; min S_B/bound = {ratio:.3f}")
    check_vacua()
    print("Zero-action vacua: identity links and constant commuting links on the compact norm shell")
    print(f"Fermion gauge Berezinian on 3^4, N = 3: |product - 1| = {check_berezinian():.1e}")
