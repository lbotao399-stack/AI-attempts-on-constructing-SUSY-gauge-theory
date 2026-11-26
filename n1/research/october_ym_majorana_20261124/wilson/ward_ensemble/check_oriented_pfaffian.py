"""Compare the sampler's quaternion updates with fundamental 2-by-2 SU(2) matrices."""

from itertools import combinations, product

import numpy as np

from wilson_gauge import adjoint, curvature, geometry, initial, mul, staple
from ward_sample import GAMMA, measure


pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
generators = -0.5j * pauli
identity = np.eye(2)
planes = list(combinations(range(4), 2))


def fundamental(q):
    return q[..., :1, None] * identity - 1j * np.einsum("...i,ijk->...jk", q[..., 1:], pauli)


def star(matrix):
    return matrix.conj().swapaxes(-1, -2)


def fields(q, n):
    links = fundamental(q).reshape((n,) * 4 + (4, 2, 2))
    rotations = np.einsum("...ij,kjl,...lm->...kim", links, generators, star(links))
    real_rotations = -2 * np.einsum("aij,...bji->...ab", generators, rotations).real
    energy = 0.0
    clovers = []
    for mu, nu in planes:
        a, b = links[..., mu, :, :], links[..., nu, :, :]
        loop = a @ np.roll(b, -1, axis=mu) @ star(np.roll(a, -1, axis=nu)) @ star(b)
        energy += (1.0 - np.trace(loop, axis1=-2, axis2=-1).real / 2.0).sum()
        # Bring the three neighboring positively oriented plaquettes to the base vertex.
        x_mu, x_nu = np.roll(a, 1, axis=mu), np.roll(b, 1, axis=nu)
        back_two = star(x_mu) @ star(np.roll(x_nu, 1, axis=mu))
        both = np.roll(np.roll(loop, 1, axis=mu), 1, axis=nu)
        clover = (
            loop
            + star(x_mu) @ np.roll(loop, 1, axis=mu) @ x_mu
            + star(x_nu) @ np.roll(loop, 1, axis=nu) @ x_nu
            + back_two @ both @ star(back_two)
        )
        clovers.append(
            -2 * np.einsum("kij,...ji->...k", generators, (clover - star(clover)) / 8).real
        )
    return energy, np.stack(clovers, axis=-2).reshape(-1, 6, 3), real_rotations.reshape(-1, 4, 3, 3)


def pfaffian_log(matrix):
    """Skew elimination with simultaneous pivot permutations."""
    a = matrix.copy()
    log_abs, phase = 0.0, 1.0 + 0j
    for j in range(0, len(a), 2):
        k = j + 1 + np.argmax(abs(a[j, j + 1 :]))
        if k != j + 1:
            a[[j + 1, k]] = a[[k, j + 1]]
            a[:, [j + 1, k]] = a[:, [k, j + 1]]
            phase *= -1
        pivot = a[j, j + 1]
        assert abs(pivot) > 1e-10
        phase *= pivot / abs(pivot)
        log_abs += np.log(abs(pivot))
        b, c = a[j, j + 2 :], a[j + 1, j + 2 :]
        a[j + 2 :, j + 2 :] += (np.outer(c, b) - np.outer(b, c)) / pivot
    return log_abs, phase


def check_oriented_pfaffian():
    n = 2
    geo = geometry(n)
    sites, forward, _ = geo
    eps = np.array([[0.0, 1.0], [-1.0, 0.0]])
    zero = np.zeros((2, 2))
    charge = np.block([[zero, eps], [eps, zero]])
    full_charge = np.kron(np.eye(n**4), np.kron(charge, np.eye(3)))
    baseline, orientation = pfaffian_log(full_charge)
    links = initial(n, np.random.default_rng(0), False)
    for mu in range(4):
        powers = (
            sites[:, mu - 1]
            if mu % 2
            else np.where(sites[:, mu] == n - 1, -n * sites[:, mu + 1], 0)
        )
        angle = np.pi * powers / n**2
        links[:, mu, 0], links[:, mu, 3] = np.cos(angle), np.sin(angle)
    rotations = fields(links, n)[2]
    shift_terms = np.zeros((12 * n**4, 12 * n**4), complex)
    for x in range(n**4):
        for mu in range(4):
            y = forward[x, mu]
            src, dst = slice(12 * x, 12 * x + 12), slice(12 * y, 12 * y + 12)
            seam = -1 if mu == 0 and sites[x, 0] == n - 1 else 1
            shift_terms[src, dst] -= seam * np.kron((np.eye(4) - GAMMA[mu]) / 2, rotations[x, mu])
            shift_terms[dst, src] -= seam * np.kron((np.eye(4) + GAMMA[mu]) / 2, rotations[x, mu].T)
    for m, expected in ((1.0, 1), (-1.25, -1)):
        explicit = np.einsum(
            "ij,jk->ik", full_charge, (4 + m) * np.eye(len(shift_terms)) + shift_terms
        )
        assert np.max(abs(explicit + explicit.T)) < 2e-14
        log_abs, phase = pfaffian_log(explicit)
        sample = measure(links, geo, m)
        assert abs(phase / orientation - expected) < 2e-12
        assert sample["sign"] == expected
        assert abs(log_abs - baseline - sample["log_abs_pf"]) < 2e-11
        print(
            f"N={n}, flux m={m:g}: sign {expected:+d}, log Pfaffian difference "
            f"{abs(log_abs - baseline - sample['log_abs_pf']):.3g}, "
            f"point-source residual {sample['source_residual']:.3g}."
        )


def main():
    rng = np.random.default_rng(927135)
    n = 4
    geo = geometry(n)
    u = initial(n, rng, True)
    energy, clovers, rotations = fields(u, n)
    quaternion_clovers, quaternion_energy = curvature(u, geo)
    err_clover = np.max(abs(clovers - quaternion_clovers))
    err_adjoint = np.max(abs(rotations - adjoint(u)))
    assert abs(energy - quaternion_energy) < 3e-12
    assert err_clover < 2e-14
    assert err_adjoint < 2e-14

    max_error = 0.0
    links_tested = 0
    parity = geo[0].sum(axis=1) % 2
    for mu, par in product(range(4), range(2)):
        sites = np.flatnonzero((parity == par) & (rng.random(len(parity)) < 0.55))
        links_tested += len(sites)
        staples = staple(u, *geo[1:], sites, mu)
        trial = u.copy()
        trial[sites, mu] = initial(n, rng, True)[sites, mu]
        difference = mul(trial[sites, mu] - u[sites, mu], staples)[:, 0].sum()
        new_energy, _, _ = fields(trial, n)
        max_error = max(max_error, abs(new_energy - energy + difference))
        u, energy = trial, new_energy
    assert max_error < 3e-12
    print(
        f"N={n}, 8 blocks, {links_tested} changed links; max price increment error {max_error:.3g}; "
        f"clover {err_clover:.3g}; adjoint transport {err_adjoint:.3g}."
    )
    check_oriented_pfaffian()


if __name__ == "__main__":
    main()
