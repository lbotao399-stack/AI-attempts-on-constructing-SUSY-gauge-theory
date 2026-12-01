"""Finite replays for the Wilson winding, spectral counts and magnetic sections."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp


def spin_frame():
    source = Path(__file__).resolve().parents[1] / "wilson_compact_ward_root" / "verify_ward.py"
    return [np.asarray(a, complex) for a in run_path(str(source))["spin_data"]()[0]]


def polynomial_identity():
    x = sp.Symbol("x", positive=True)
    for n, k in [(3, 3), (5, 2), (7, 2)]:
        # sin(n theta)/sin(theta) = U_(n-1)(cos(theta)).
        base = sp.chebyshevu(n - 1, sp.Symbol("y")).subs(sp.Symbol("y"), sp.sqrt(1 - x*x)) / n
        q = sp.expand(base ** (2*k))
        primitive = sp.integrate(sp.cancel((1-q)/x), x)
        p = sp.expand(primitive - primitive.subs(x, 1))
        assert sp.expand(x * sp.diff(p, x) - 1 + q) == 0
        assert q.subs(x, 0) == 1 and p.subs(x, 1) == 0
        assert sp.degree(p, x) == 2*k*(n-1) and sp.expand(p.subs(x, -x) - p) == 0
    print("Exact even polynomial majorants at three degrees and orders")


def wilson_algebra(gamma):
    rng = np.random.default_rng(98)
    n = 2
    sites = list(product(range(n), repeat=4))
    eye = np.eye(3*len(sites))
    shifts = []
    for mu in range(4):
        shift = np.zeros_like(eye)
        for i, pos in enumerate(sites):
            rot, _ = np.linalg.qr(rng.normal(size=(3, 3)))
            rot[:, 0] *= np.linalg.det(rot)
            neighbor = list(pos)
            neighbor[mu] = (neighbor[mu] + 1) % n
            j = sites.index(tuple(neighbor))
            sign = -1 if mu == 0 and pos[mu] == n-1 else 1
            shift[3*i:3*i+3, 3*j:3*j+3] = sign * rot
        shifts.append(shift)
    mass = -1/2592
    w = [eye-(t+t.T)/2 for t in shifts]
    d = [(t-t.T)/2 for t in shifts]
    D = np.kron(np.eye(4), mass*eye + sum(w))
    D = D + sum(np.kron(g, diff) for g, diff in zip(gamma, d))
    square = np.kron(np.eye(4), mass**2*eye + 2*(1+mass)*sum(w))

    def comm(a, b):
        return a @ b - b @ a

    for i, j in combinations(range(4), 2):
        G = eye - shifts[i]
        ordered = (G.T @ w[j] @ G + G.T @ comm(G, w[j])) / 2
        assert np.allclose(ordered, w[i] @ w[j], atol=2e-14)
        square += np.kron(np.eye(4), ordered + ordered.T)
        square = square + np.kron(gamma[j], comm(w[i], d[j]))
        square += np.kron(gamma[i], comm(w[j], d[i]))
        square -= np.kron(gamma[i]@gamma[j], comm(d[i], d[j]))
    assert np.max(np.abs(D.conj().T @ D-square)) < 2e-13
    print("Full Wilson square and ordered commutators on 64 nonconstant compact adjoint links")


def closed_walk_test(gamma):
    n = 4
    rng = np.random.default_rng(15)
    rotations = []
    for _ in range(4):
        r, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        r[:, 0] *= np.linalg.det(r)
        rotations.append(r)
    traces = []
    for spin in ([1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1]):
        sums = np.zeros(n+1)
        for labels in product(range(n), repeat=4):
            mom = np.pi * (2*np.array(labels)+spin)/n
            D = (4-1/2592)*np.eye(12, dtype=complex)
            for g, r, angle in zip(gamma, rotations, mom):
                t = np.exp(1j*angle)*r
                D -= (np.kron(np.eye(4)-g, t)+np.kron(np.eye(4)+g, t.conj().T))/2
            eig = np.linalg.eigvalsh(D.conj().T @ D / 64)
            sums += np.array([np.sum(eig**j) for j in range(n+1)])
        traces.append(sums)
    assert np.max(np.ptp(np.array(traces)[:, :n], axis=0)) < 1e-10
    assert np.ptp(np.array(traces)[:, n]) > 1e-6
    print("Spin-independent traces through degree N-1 and visible winding at degree N")


def momenta(period, angles):
    return np.stack(np.meshgrid(*[(2*np.pi*np.arange(period)+angle)/period
                                  for angle in angles], indexing="ij"), axis=-1)


def flat_product(period, angles, mass):
    p = momenta(period, angles)
    w = (1-np.cos(p)).sum(axis=-1)
    if mass is None:
        eig = 2*w
        if np.all(angles == 0):
            eig = eig.copy()
            eig.flat[0] = 1
        return np.log(eig).sum()
    return np.log((mass+w)**2+(np.sin(p)**2).sum(axis=-1)).sum()


def row_energy(period, angles, axis, mass):
    k = momenta(period, np.delete(angles, axis))
    w = (1-np.cos(k)).sum(axis=-1)
    if mass is None:
        return 2*np.arcsinh(np.sqrt(w/2))
    b = 1+mass+w
    return 2*np.arcsinh(np.sqrt(((b-1)**2+(np.sin(k)**2).sum(axis=-1))/(4*b)))


def row_increment(period, angles, axis, new_angle, mass):
    e = row_energy(period, angles, axis, mass)
    denominator = 2*np.sinh(period*e/2)**2 + 1-np.cos(angles[axis])
    numerator = np.cos(angles[axis])-np.cos(new_angle)
    return np.sum(np.log1p(numerator/denominator))


def holonomy_test():
    alpha = np.array([0.29, -0.83, 0.60, 0.14])
    for n in (3, 4, 5):
        # Largest gauge angle first, with the determinant zero removed in the base.
        ax = np.argmax(abs(alpha))
        old = np.zeros(4)
        e = row_energy(n, old, ax, None).ravel()[1:]
        g = np.log(2*(1-np.cos(alpha[ax]))) + np.log1p(
            (1-np.cos(alpha[ax]))/(2*np.sinh(n*e/2)**2)).sum()
        old[ax] = alpha[ax]
        for i in [j for j in range(4) if j != ax]:
            g += row_increment(n, old, i, alpha[i], None)
            old[i] = alpha[i]
        direct = 2*np.log(n) + flat_product(n, alpha, None) - flat_product(n, np.zeros(4), None)
        assert abs(g-direct) < 3e-12
        assert np.exp(g) >= np.linalg.norm(alpha)**2/np.pi**2
        for mass in (-1/2592, 0, 1/2592):
            for seam in (1, 2, 3):
                spin = np.zeros(4)
                spin[:seam] = np.pi
                row = row_increment(n, spin, seam, np.pi, mass)
                flipped = spin.copy()
                flipped[seam] = np.pi
                actual = flat_product(n, flipped, mass)-flat_product(n, spin, mass)
                assert abs(3*actual-3*row) < 4e-12 and row > 0
                # The two charged color lines; the neutral one cancels.
                shifted = spin.copy()
                total = 0.
                for axis in (1, 2, 3, 0):
                    total += row_increment(n, shifted, axis, spin[axis]+alpha[axis], mass)
                    shifted[axis] += alpha[axis]
                actual = (flat_product(n, spin+alpha, mass) + flat_product(n, spin-alpha, mass)
                          - 2*flat_product(n, spin, mass))
                assert abs(2*total-actual) < 4e-12
    print("Flat Pfaffian spin products and regular-flat gauge/charged holonomy factors")


def pole_mass_test():
    # Sum the resolved low transverse rows in high precision relative to the error
    # under test; all omitted rows have the exponential tail in flat_review.md.
    labels = np.stack(np.meshgrid(*[np.arange(-7, 8)]*3, indexing="ij"), axis=-1)
    x = 2*np.pi*labels + np.array([np.pi, 0, 0])
    q2 = (x*x).sum(axis=-1)
    fourth = (x**4).sum(axis=-1)
    for z in (-1.0, 0.0, 1.0):
        omega = np.sqrt(q2+z*z)
        limit = 6*(np.log1p(np.exp(-omega))-np.log1p(-np.exp(-omega))).sum()
        coeff = np.sum((q2*q2+fourth+2*z*z*q2)/(omega*np.sinh(omega)))
        errors = []
        for n in (256, 512, 1024):
            k = x/n
            m = np.expm1(z/n)
            w = (2*np.sin(k/2)**2).sum(axis=-1)
            e = 2*np.arcsinh(np.sqrt(((m+w)**2+(np.sin(k)**2).sum(axis=-1))/(4*(1+m+w))))
            exp_e = np.exp(-n*e)
            actual = 6*(np.log1p(exp_e)-np.log1p(-exp_e)).sum()
            errors.append(abs(n*n*(actual-limit)/coeff-1))
        assert coeff > 0 and errors[-1] < errors[0]
        for n, error in zip((256, 512, 1024), errors):
            assert error <= (30/n**2 if z == 0 else 2/n)
    print("Positive free-pole-matched second-order coefficient on three signed mass scalings")


def homogeneous_kernel():
    source = Path(__file__).resolve().parents[1] / "wilson_compact_ward_root" / "verify_ward.py"
    gamma = run_path(str(source))["spin_data"]()[0]
    eye = sp.eye(3)
    generators = [sp.Matrix.hstack(*(eye[:, axis].cross(eye[:, j]) for j in range(3)))
                  for axis in range(3)]
    # Exact lump at rational cos(t), sin(t); the chosen thermal momentum is pi/4.
    cos_t, sin_t = sp.Rational(9999, 10001), sp.Rational(200, 10001)
    mass = cos_t-1
    def rotation(axis, cosine, sine):
        return eye + sine*generators[axis] + (1-cosine)*generators[axis]**2
    for sign in (1, -1):
        color = sp.Matrix([1, sign*sp.I, 0])
        spin = (gamma[1]-sign*sp.I*gamma[0]).nullspace()
        assert len(spin) == 2
        phase = (1+sign*sp.I)/sp.sqrt(2)
        shifts = [rotation(0, cos_t, sin_t), rotation(1, cos_t, sin_t), eye,
                  phase*rotation(2, 1/sp.sqrt(2), 1/sp.sqrt(2))]
        D = (mass+4)*sp.eye(12)
        for g, shift in zip(gamma, shifts):
            D -= (sp.kronecker_product(sp.eye(4)-g, shift)
                  + sp.kronecker_product(sp.eye(4)+g, shift.H))/2
        for v in spin:
            assert (D*sp.kronecker_product(v, color)).applyfunc(sp.simplify) == sp.zeros(12, 1)
    print("Four exact thermal zero modes on homogeneous compact links at m=-2/10001")


def flux_residual(L, gamma, v, corrected=False):
    B = 4*np.pi
    phases = (0.7, -0.4, 0.25, 1.12)
    coord = np.arange(L)/L

    def plane(phix, phiy):
        x, y = coord[:, None], coord[None, :]
        f = np.zeros((L, L), complex)
        raised = np.zeros_like(f)
        for j in range(-7, 8):
            t = x-j-phiy/B
            term = np.exp(1j*(j*phix+(B*j+phiy)*y) - B*t**2/2)
            f += term
            raised += (16*B**4*t**4 - 48*B**3*t**2 + 12*B**2) * term
        return f, raised

    first, first_raised = plane(*phases[:2])
    second, second_raised = plane(*phases[2:])
    field = first[:, :, None, None] * second[None, None, :, :]
    if corrected:
        field += (first_raised[:, :, None, None]*second[None, None, :, :]
                  + first[:, :, None, None]*second_raised[None, None, :, :])/(192*B*L**2)
    field = field[..., None]*v
    out = np.zeros_like(field)
    for axis in range(4):
        factor = np.ones((L,)*4, complex)
        if axis % 2 == 0:
            shape = [1]*3
            shape[axis] = L
            seam = [slice(None)]*4
            seam[axis] = -1
            factor[tuple(seam)] *= np.exp(1j*(phases[axis]+B*coord)).reshape(shape)
        else:
            shape = [1]*4
            shape[axis-1] = L
            factor *= np.exp(-1j*B*coord/L).reshape(shape)
            seam = [slice(None)]*4
            seam[axis] = -1
            factor[tuple(seam)] *= np.exp(1j*phases[axis])
        plus = factor[..., None]*np.roll(field, -1, axis=axis)
        minus = np.roll(factor.conj()[..., None]*field, 1, axis=axis)
        out += field-(plus+minus)/2 + (plus-minus) @ gamma[axis].T / 2
    norm = np.linalg.norm(field.ravel())
    unshifted = np.linalg.norm(out.ravel())/norm
    shifted = np.linalg.norm((out-B/L**2*field).ravel())/norm
    return unshifted, shifted


def flux_test(gamma):
    e = np.eye(4)
    proj = (e-1j*gamma[0]@gamma[1]) @ (e-1j*gamma[2]@gamma[3])/4
    v = np.linalg.eigh(proj)[1][:, -1]
    for L in (4, 8, 12):
        raw, shifted = flux_residual(L, gamma, v)
        assert 11 < L**2*raw < 14 and L**3*shifted < 25
        _, improved = flux_residual(L, gamma, v, corrected=True)
        assert L**4*improved < 100
        phase = np.exp(-2j*np.pi*np.arange(L)[:, None]/L**2)*np.ones((1, L))
        seam = np.ones_like(phase)
        seam[-1] = np.exp(2j*np.pi*np.arange(L)/L)
        plaquette = seam*np.roll(phase, -1, axis=0)*np.roll(seam.conj(), -1, axis=1)*phase.conj()
        assert np.max(np.abs(plaquette-np.exp(-2j*np.pi/L**2))) < 2e-14
    print("Quantized plaquette through both seams; massless, tuned and corrected theta-spinor residuals")


if __name__ == "__main__":
    gamma = spin_frame()
    polynomial_identity()
    wilson_algebra(gamma)
    closed_walk_test(gamma)
    holonomy_test()
    pole_mass_test()
    flux_test(gamma)
    homogeneous_kernel()
