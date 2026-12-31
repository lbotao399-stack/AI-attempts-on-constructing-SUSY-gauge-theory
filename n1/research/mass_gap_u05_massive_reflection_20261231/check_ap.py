"""Independent Fourier blocks for 4^4 SU(2) links constant in each direction.

The backgrounds need not commute. This samples admissible fields, without replacing
the original Haar integral by a discrete ensemble.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import product
import numpy as np


def require(p, why):
    if not p:
        raise SystemExit("FAIL " + why)


def compare(x, y, why, tol=5e-11):
    require(np.max(np.abs(x-y)) <= tol*max(1., np.max(np.abs(y))), why)


N = 4
V = N**4
E = np.eye(12)
P = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
GAMMA = [np.kron(P[1], b) for b in P] + [np.kron(P[0], np.eye(2))]
G = np.kron(P[2], np.eye(6))
C = np.kron(np.kron(-P[2], 1j*P[1]), np.eye(3))
MOM = np.array(list(product(range(N), repeat=4)))
PHASE = np.exp(1j*(2*MOM+1)*np.pi/N)
OPPOSITE = np.ravel_multi_index((N-1-MOM).T, (N,)*4)


def rotation(axis, angle):
    return np.cos(angle)*np.eye(2)+1j*np.sin(angle)*P[axis]


def wilson(case):
    base = rotation(2, np.pi/(2*N)) if case in (1, 3) else np.eye(2)
    links = [base @ rotation(mu % 3, .00062*(1+mu/9) if case >= 2 else 0.)
             for mu in range(4)]
    plaquettes = [2-np.trace(a@b@a.conj().T@b.conj().T).real for a in links for b in links]
    require(240**2*max(plaquettes) < 1., "plaquette admission")
    if case >= 2:
        require(max(plaquettes) > 1e-13, "noncommuting links")
    w = np.broadcast_to(3*E, (V, 12, 12)).astype(complex)
    for mu, a in enumerate(links):
        compare(np.linalg.det(a), 1., "SU(2) determinant")
        compare(a.conj().T@a, np.eye(2), "SU(2) norm")
        r = np.array([[np.trace(b@a@q@a.conj().T).real/2 for q in P] for b in P])
        compare(r.T@r, np.eye(3), "adjoint norm")
        compare(np.linalg.det(r), 1., "adjoint orientation")
        t = PHASE[:, mu, None, None]*r
        w += np.kron(GAMMA[mu]-np.eye(4), t)/2
        w -= np.kron(GAMMA[mu]+np.eye(4), t.conj().transpose(0, 2, 1))/2
    h = G@w
    compare(h, h.conj().transpose(0, 2, 1), "Hermitian Wilson symbol")
    e, q = np.linalg.eigh(h)
    require(.5 < np.min(abs(e)) and np.max(abs(e)) < 7.5, "spectral enclosure")
    return e, q


def dirac(q, sign):
    return (E + G@((q*sign[:, None, :])@q.conj().transpose(0, 2, 1)))/2


def skew(a):
    return np.max(np.abs(a+a[OPPOSITE].transpose(0, 2, 1)))


def mass(d, m):
    b = m*E+(1-m)*d
    require(skew(C@b) < 1e-11, "charge skewness pairs opposite AP momenta")
    return b


def free_energy(b):
    phases, logs = np.linalg.slogdet(C@b)
    compare(phases.prod(), 1., "determinant phase", 1e-8)
    return logs.sum()/2


def insertion(b):
    # - (C b)^(-1) with the fixed two-point orientation.
    covariance = np.linalg.inv(b)@C
    require(skew(covariance) < 2e-9, "contraction skewness")
    return covariance.mean(0)-C


def main():
    compare(PHASE**N, -1., "four AP seams")
    compare(PHASE[OPPOSITE], PHASE.conj(), "momentum reversal")
    compare(C@C, -E, "charge convention")
    worst = coarse = 0.
    for case in range(4):
        e, q = wilson(case)
        d = dirac(q, np.sign(e))
        star = d.conj().transpose(0, 2, 1)
        compare((star+d)/2, star@d, "overlap circle")
        if case == 1:
            require((np.linalg.svd(d, compute_uv=False) < 1e-12).sum() == 8,
                    "flat holonomy near the singular vacuum")
        for m in (1/8, 1/32, 1/128):
            a = mass(d, m)
            compare(a.conj().transpose(0, 2, 1)@a, m*m*E+(1-m*m)*(star@d),
                    "positive massive floor")
            require(np.min(np.linalg.svd(a, compute_uv=False)) >= m-1e-12, "inverse cost")
            log_m = free_energy(a)
            for t in (m/3, m):
                b = mass(d, t)
                log_t = free_energy(b)
                require(log_m-log_t >= 6*V*(m*m-t*t)/199 - 1e-10, "volume barrier")
                # Below the small-error window the operator estimate remains
                # testable. We make no heat envelope claim there.
                for u in (0.5, 1., 2.):
                    soft = mass(dirac(q, np.tanh(u*e)), t)
                    observed = np.max(np.linalg.svd(soft-b, compute_uv=False))
                    require(observed <= np.exp(-u)+1e-13, "short heat operator error")
                    coarse = max(coarse, observed)
                for u in (17., 19., 22.):
                    z = 6*V*np.exp(-u)/m
                    require(10*z <= 1, "time window")
                    soft = mass(dirac(q, np.tanh(u*e)), t)
                    require(np.max(np.linalg.svd(soft-b, compute_uv=False)) <=
                            np.exp(-u)+1e-13, "heat operator error")
                    log_u = free_energy(soft)
                    # Difference of the two unnormalized insertions divided by Z_m.
                    delta = abs(np.exp(log_u-log_m)*insertion(soft)
                                -np.exp(log_t-log_m)*insertion(b))
                    cost = 2*z*(1/m+1)
                    require(np.max(delta) <= cost+3e-10, "bilinear envelope")
                    worst = max(worst, np.max(delta))
    require(coarse > 1e-3, "short heat probe was vacuous")
    print(f"PASS 4 AP backgrounds, 3072 modes each, 72+72 heat comparisons, "
          f"short-time norm {coarse:.4g}, "
          f"max scaled bilinear error {worst:.4g}")


if __name__ == "__main__":
    main()
