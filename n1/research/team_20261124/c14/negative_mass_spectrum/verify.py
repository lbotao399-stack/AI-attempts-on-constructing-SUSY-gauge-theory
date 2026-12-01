"""Finite replay for the signed Wilson spectral split (NumPy, SciPy, SymPy)."""

from functools import cache
from itertools import combinations, product
from math import cos, exp, pi, sin, sqrt

import numpy as np
import scipy.linalg as la
import sympy as sp


def spin_matrices():
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
             np.diag([1, -1])]
    zero = np.zeros((2, 2))
    epsilon = np.array([[0, 1], [-1, 0]])
    gamma = [np.diag([1, 1, -1, -1])]
    gamma += [np.block([[zero, 1j * p], [-1j * p, zero]]) for p in pauli]
    charge = np.block([[zero, epsilon], [epsilon, zero]])
    for g in gamma:
        np.testing.assert_allclose(g.T @ charge, -charge @ g)
    return gamma, charge


def rotation(axis, angle):
    # The adjoint of exp(-i angle sigma_axis/2).
    first, second = (axis + 1) % 3, (axis + 2) % 3
    mat = np.eye(3)
    mat[first, first] = mat[second, second] = cos(angle)
    mat[first, second], mat[second, first] = -sin(angle), sin(angle)
    return mat


def thermal_shifts(n, curved, angle=0.03125):
    sites = list(product(range(n), repeat=4))
    index = {x: i for i, x in enumerate(sites)}
    shifts = []
    for mu in range(4):
        shift = np.zeros((3 * len(sites), 3 * len(sites)))
        for i, x in enumerate(sites):
            y = list(x)
            y[mu] = (y[mu] + 1) % n
            j = index[tuple(y)]
            link = np.eye(3)
            if mu == 0 and x[0] == n - 1:
                # Nontrivial temporal holonomy, multiplied by the thermal sign.
                link = -np.diag([-1., -1., 1.])
            elif curved and x == (0, 0, 0, 0) and mu in (1, 2):
                link = rotation(mu, angle)
            shift[3*i:3*i+3, 3*j:3*j+3] = link
        shifts.append(shift)
    return shifts


def pfaffian_logphase(matrix):
    """Return log absolute Pfaffian and unit phase by skew elimination."""
    np.testing.assert_allclose(matrix, -matrix.T, atol=1e-11)
    a = matrix.astype(complex, copy=True)
    logabs, phase = 0., 1. + 0j
    for k in range(0, len(a), 2):
        j = k + 1 + np.argmax(np.abs(a[k, k+1:]))
        if j != k + 1:
            a[[k+1, j], :] = a[[j, k+1], :]
            a[:, [k+1, j]] = a[:, [j, k+1]]
            phase = -phase
        pivot = a[k, k+1]
        assert abs(pivot) > 1e-13
        logabs += np.log(abs(pivot))
        phase *= pivot / abs(pivot)
        x, y = a[k, k+2:], a[k+1, k+2:]
        change = np.outer(x / pivot, y)
        a[k+2:, k+2:] += change.T - change
    return logabs, phase


def wilson_fixture(curved):
    n, t = 3, 1 / 4096
    volume = n**4
    shifts = thermal_shifts(n, curved)
    gamma, charge = spin_matrices()
    h = 4 * np.eye(3 * volume) - sum((u + u.T) / 2 for u in shifts)
    # The orthogonal basis acts on site and adjoint color, preserving C.
    energies, basis = la.eigh(h)
    dim_low = int(np.count_nonzero(energies < 2*t))
    assert dim_low == 2
    assert energies[dim_low] - 2*t > .01
    assert (np.linalg.norm(shifts[1] @ shifts[2] - shifts[2] @ shifts[1]) > 1e-10) == curved
    d = np.kron(np.diag(energies - t), np.eye(4)).astype(complex)
    for u, g in zip(shifts, gamma):
        d += np.kron(basis.T @ ((u-u.T) / 2) @ basis, g)
    if curved:
        spatial_bumps(shifts, basis, d, n, t)
    c = np.kron(np.eye(3 * volume), charge)
    # This index order is (space/color eigenvector, spin).
    a = (c @ d)
    low = 4 * dim_low
    high = a[low:, low:]
    d_high = d[low:, low:]
    np.testing.assert_allclose((d_high+d_high.conj().T)/2,
                               np.diag(np.repeat(energies[dim_low:] - t, 4)),
                               atol=1e-11)
    high_log, high_phase = pfaffian_logphase(high)
    # In this spin basis Pf(C_spin)=-1. Both signs from -C cancel in dimension four.
    np.testing.assert_allclose(high_phase * (-1)**(3*volume-dim_low), 1, atol=1e-9)
    effective = a[:low, :low] - a[:low, low:] @ la.solve(high, a[low:, :low])
    low_log, low_phase = pfaffian_logphase(effective)
    whole_log, whole_phase = pfaffian_logphase(a)
    np.testing.assert_allclose(whole_log, high_log + low_log, atol=1e-8, rtol=0)
    np.testing.assert_allclose(whole_phase, high_phase*low_phase, atol=1e-9)
    assert low <= 12 * exp(2) * (1 + n * sqrt(pi*t/8))**4

    # gamma5 D is Hermitian, and its square is D^dagger D.
    gamma5 = gamma[0] @ gamma[1] @ gamma[2] @ gamma[3]
    herm = np.kron(np.eye(3*volume), gamma5) @ d
    np.testing.assert_allclose(herm, herm.conj().T, atol=1e-11)
    eps = 2*t
    vals, vecs = la.eigh(herm, subset_by_value=(-eps, eps))
    assert len(vals) == 8 and np.max(np.abs(vals)) < 0.99*eps
    # Return right singular modes to site coordinates before taking local blocks.
    modes = (np.kron(basis, np.eye(4)) @ vecs).reshape(volume, 12, -1)
    q = eps + t
    limit = (sqrt(505*q/384) + 1/sqrt(volume))**2
    for local in modes:
        assert la.svdvals(local)[0]**2 <= limit + 1e-10
    return low, len(vals)


def spatial_bumps(shifts, basis, d, n, t):
    """Check both the proof's bump and a selective auxiliary fixture."""
    scalar_size = len(basis)
    h_sp = 3*np.eye(scalar_size) - sum((u+u.T)/2 for u in shifts[1:])
    # H_sp preserves time slices. Keep each eigensystem in its own slice.
    slice_size = 3*n**3
    slice_eig = [la.eigh(h_sp[i:i+slice_size, i:i+slice_size])
                 for i in range(0, scalar_size, slice_size)]
    phi = la.block_diag(*(vectors for energies, vectors in slice_eig))
    energies = np.concatenate([values for values, vectors in slice_eig])
    frame = np.kron(basis.T @ phi, np.eye(4))
    original = frame.T @ d @ frame
    for name, mu in (("literal", 128/n**4), ("selective", t)):
        u = t + mu
        active = energies < 1024*u
        rank = 4*np.count_nonzero(active)
        if name == "literal":
            assert np.all(active)
        else:
            assert 0 < rank < len(original)
        b = np.repeat(2*u*active, 4)
        shifted = original + np.diag(b)
        active_indices = np.flatnonzero(b)
        source = np.eye(len(b))[:, active_indices]
        lifted = la.solve(shifted, source)
        k = np.eye(rank) - 2*u*lifted[active_indices, :]
        assert la.svdvals(k)[0] <= 1+2e-9
        # det(D)/det(D_*) = det(K), including the complex phase.
        sign1, log1 = np.linalg.slogdet(original)
        sign2, log2 = np.linalg.slogdet(shifted)
        signk, logk = np.linalg.slogdet(k)
        np.testing.assert_allclose(sign1, sign2*signk, atol=1e-8)
        np.testing.assert_allclose(log1-log2, logk, atol=1e-7, rtol=0)
        for layer in np.array_split(energies, n):
            mask = layer < 1024*u
            # Two canonical spin components in the one-slice Fock space.
            invoice = 2*np.log1p(2*u/(1-t+layer[mask])).sum()
            upper = 2*np.count_nonzero(mask)*np.log1p(2*u/(1-t))
            assert 0 <= invoice <= upper+1e-10
        print(f"Spatial bump {name}: spinful rank {rank}, "
              f"contraction, determinant, {n} slice invoices checked")


def fock_fixture():
    # All eight occupations for three modes, with a non-diagonal common
    # congruence generated by pair annihilation on modes 0 and 1.
    t = sp.Rational(1, 16)
    u = sp.Rational(1, 8)
    spec = (0, sp.Rational(1, 8), 2)
    old = [1-t+w for w in spec]
    new = [old[i]+(2*u if i < 2 else 0) for i in range(3)]
    occupations = list(product((0, 1), repeat=3))
    pair = sp.eye(8)
    for i, (a, b, c) in enumerate(occupations):
        if a and b:
            pair[occupations.index((0, 0, c)), i] = sp.Rational(1, 3)
    def density(eigenvalues):
        middle = [sp.prod(x for occupied, x in zip(occ, eigenvalues)
                          if not occupied) for occ in occupations]
        return pair*sp.diag(*middle)*pair.T
    f0, f1 = density(old), density(new)
    upper = (1+2*u/(1-t))**2
    assert f0*f1 != f1*f0
    assert (f1-f0).is_positive_semidefinite
    assert (upper*f0-f1).is_positive_semidefinite


def pfaffian_exact(a):
    assert a == -a.T

    @cache
    def expand(indices):
        if not indices:
            return sp.Integer(1)
        return sum((-1)**(j+1) * a[indices[0], indices[j]]
                   * expand(indices[1:j] + indices[j+1:])
                   for j in range(1, len(indices)) if a[indices[0], indices[j]])

    return expand(tuple(range(a.rows)))


def source_fixture():
    # Whole even source polynomial via all bordered coefficients. The physical
    # variables are ordered high then low and eta^T psi gives the border -I.
    j = sp.Matrix([[0, 1], [-1, 0]])
    high = sp.diag(2*j, 3*j)
    mix = sp.Matrix([[1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 0, 1], [0, 1, 0, 1]])
    sources = -sp.eye(8)
    total = saturated = 0
    for small in (sp.diag(j, -j), sp.diag(j, sp.zeros(2))):
        low = small - mix.T * high.inv() * mix
        a = high.row_join(mix).col_join((-mix.T).row_join(low))
        for k in range(0, 9, 2):
            for indices in combinations(range(8), k):
                src = sources[:, list(indices)]
                full = a.row_join(src).col_join((-src.T).row_join(sp.zeros(k)))
                coupling = mix.row_join(src[:4, :])
                retained = low.row_join(src[4:, :]).col_join(
                    (-src[4:, :].T).row_join(sp.zeros(k)))
                schur = retained + coupling.T * high.inv() * coupling
                answer = pfaffian_exact(full)
                assert answer == pfaffian_exact(high) * pfaffian_exact(schur)
                if k == 0:
                    assert (answer == 0) == (small.det() == 0)
                if k == 8:
                    assert answer == 1
                if small.det() == 0 and answer:
                    saturated += 1
                total += 1
    assert saturated > 1
    return total, saturated


def singular_bump_fixture():
    """Auxiliary source identity for an exactly singular contraction."""
    x = sp.Matrix([[0, sp.Rational(1, 4), 0],
                   [0, sp.Rational(1, 2), sp.Rational(1, 4)], [0, 0, 1]])
    d = sp.diag(x, x.T)
    j = sp.eye(3)[:, :2]
    inject = sp.diag(j, j)

    def charge(n):
        z = sp.zeros(n)
        return z.row_join(sp.eye(n)).col_join((-sp.eye(n)).row_join(z))

    c, ca = charge(3), charge(2)
    shifted = d + inject*inject.T
    k = sp.eye(4) - inject.T * shifted.inv() * inject
    assert k.rank() == 2
    assert (sp.eye(4)-k.T*k).is_positive_semidefinite
    star, cross, aux = -c*shifted, c*inject, -ca
    assert star + cross*aux.inv()*cross.T == -c*d
    assert aux + cross.T * star.inv() * cross == -ca*k
    count = survived = 0
    for degree in range(0, 7, 2):
        for subset in combinations(range(6), degree):
            src = -sp.eye(6)[:, list(subset)]
            direct = (-c*d).row_join(src).col_join((-src.T).row_join(sp.zeros(degree)))
            couplings = cross.row_join(src)
            small = sp.diag(aux, sp.zeros(degree)) + couplings.T * star.inv() * couplings
            coeff = pfaffian_exact(direct)
            assert pfaffian_exact(aux)*coeff == pfaffian_exact(star)*pfaffian_exact(small)
            count += 1
            survived += bool(coeff)
    assert coeff == -1  # Full six-source term in the chosen bordered order.
    assert survived > 1
    return count, survived


def flat_bump_ratio(n):
    """Finite Fourier product on a twisted torus, summing only active triples."""
    t = 1/4000
    u = t + 128/n**4
    gamma = np.stack(spin_matrices()[0])
    assert t >= 1/n**4 and 1 + sqrt(505/(768*(1-t))) < 4
    # A charged zero four-momentum occurs for spatially trivial holonomy
    # and a temporal pi twist. Its Wilson spin matrix is -t I.
    zero_mode_log = 0.5*(np.linalg.slogdet((2*u-t)*np.eye(4))[1]
                         -np.linalg.slogdet(-t*np.eye(4))[1])
    np.testing.assert_allclose(zero_mode_log, 2*np.log((2*u-t)/t), atol=1e-14)
    total = 0.
    active = transition = counted = zero_time_colors = 0
    for color in (-1, 0, 1):
        # Commuting adjoint holonomies have angles 0 and ±theta. The
        # temporal theta=pi cancels the thermal sign on two color lines.
        angle = (pi + color*pi) % (2*pi)
        p0 = (2*pi*np.arange(n) + angle)/n
        zero_time_colors += int(p0[0] == 0)
        space = [(2*pi*np.arange(n)+color*h)/n for h in (pi/3, pi/4, -pi/5)]
        candidates = [p[2*np.sin(p/2)**2 < 3*u] for p in space]
        time_shell = np.cos(p0) <= 0.
        for p in product(*candidates):
            ws = sum(2*np.sin(np.array(p)/2)**2)
            if ws >= 3*u:
                continue
            shift = 2*u*min(1., 3-ws/u)
            active += n
            transition += int(ws > 2*u)*n
            momenta = np.column_stack((p0, *(np.full(n, v) for v in p)))
            mass = ws + 2*np.sin(p0/2)**2 - t
            sine = np.sin(momenta)
            denom = mass**2 + np.sum(sine*sine, axis=1)
            w = 2*np.sin(momenta/2)**2
            cross = sum(w[:, i]*w[:, j] for i, j in combinations(range(4), 2))
            np.testing.assert_allclose(denom, t*t + 2*(1-t)*w.sum(axis=1) + 2*cross,
                                       rtol=1e-12, atol=1e-15)
            logratio = np.log1p(shift*(2*mass+shift)/denom)
            spin = 1j*np.einsum('tm,mij->tij', sine, gamma) + mass[:, None, None]*np.eye(4)
            sign0, log0 = np.linalg.slogdet(spin)
            sign1, log1 = np.linalg.slogdet(spin + shift*np.eye(4))
            np.testing.assert_allclose(sign0, 1, atol=1e-12)
            np.testing.assert_allclose(sign1, 1, atol=1e-12)
            np.testing.assert_allclose((log1-log0)/2, logratio, rtol=2e-9, atol=5e-15)
            assert np.min(logratio) > 0
            total += logratio.sum()
            # For ws<=2u and cos(p0)<=0, mass>=1-t, denom<=6,
            # hence each such log ratio is at least log(1+u/2).
            if ws <= 2*u:
                assert np.min(logratio[time_shell]) >= np.log1p(u/2)
                counted += np.count_nonzero(time_shell)
    lower = counted*np.log1p(u/2)
    assert zero_time_colors == 2 and total >= lower > 0
    assert counted >= 3*(n//2-1)*int(n*sqrt(u)/pi)**3
    print(f"Flat smooth bump N={n}: {active} active and {transition} taper modes, "
          f"{counted} counted modes, log ratio {total:.10g} >= {lower:.10g}.")


def curved_operator_fixture():
    gamma, _ = spin_matrices()
    n, t = 3, 1/4096
    volume = n**4
    one = np.eye(12*volume)
    gamma5 = np.kron(np.eye(3*volume), gamma[0] @ gamma[1] @ gamma[2] @ gamma[3])
    for angle in (2e-7, 0.03125):
        shifts = thermal_shifts(n, True, angle)
        eps = 0.
        for i, j in combinations(range(4), 2):
            # Each block row of the commutator has a single endpoint x+i+j.
            comm = shifts[i] @ shifts[j] - shifts[j] @ shifts[i]
            blocks = comm.reshape(volume, 3, volume, 3).sum(axis=2)
            eps = max(eps, np.linalg.svd(blocks, compute_uv=False).max())
        assert eps > 1e-9 and (eps < t/120) == (angle < 1e-6)
        w = np.kron(4*np.eye(3*volume)-sum((u+u.T)/2 for u in shifts), np.eye(4))
        d0 = w + sum(np.kron((u-u.T)/2, g) for u, g in zip(shifts, gamma))
        for mass_abs in (t, 1.):
            d = d0-mass_abs*one
            rhs = (mass_abs**2-30*eps)*one + 2*(1-mass_abs)*w
            left, right = d @ d.conj().T - rhs, d.conj().T @ d - rhs
            # Both orders have the same spectrum, related by gamma5.
            np.testing.assert_allclose(left, gamma5 @ right @ gamma5, atol=1e-12)
            bottom = la.eigvalsh(right, subset_by_index=[0, 0])[0]
            assert bottom > -1e-10
        print(f"Curved 3^4 kernel: plaquette defect {eps:.8g}, both orders "
              "bounded at t=1/4096 and t=1.")
    raw = 1 + sp.Rational(3, 2)*sp.Rational(505, 384)/(1-sp.Rational(1, 2592)) + sp.Rational(1, 2)
    assert raw < 4
    print(f"Exact curved source constant: {raw} < 4.")


if __name__ == "__main__":
    for curved in (False, True):
        dims = wilson_fixture(curved)
        print(f"Wilson 3^4 {'curved' if curved else 'flat toron'}: "
              f"spinful low rank {dims[0]}, small singular rank {dims[1]}")
    fock_fixture()
    print("Exact Fock fixture: all 8 occupations, both transfer inequalities.")
    count, saturated = source_fixture()
    print(f"Exact skew fixtures: {count} even source coefficients, "
          f"{saturated} nonzero coefficients on the singular fixture.")
    count, survived = singular_bump_fixture()
    print(f"Exact singular bump: {count} even source coefficients, "
          f"{survived} nonzero after eliminating the shifted block.")
    for period in (64, 256):
        flat_bump_ratio(period)
    curved_operator_fixture()
