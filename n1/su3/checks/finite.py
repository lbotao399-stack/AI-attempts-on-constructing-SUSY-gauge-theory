"""Numerical regression on all 512 physical coordinates. NumPy only."""
import itertools
import numpy as np

rng = np.random.default_rng(305)
eye = np.eye
p = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
gamma = [np.kron(p[1], s) for s in p] + [np.kron(p[0], eye(2))]
chir = np.kron(p[2], eye(2))
spin_j = np.kron(eye(2), (1j * p[1]).real)
sites = list(itertools.product(range(2), repeat=4))
N = 32 * len(sites)
C = np.kron(eye(len(sites)), np.kron(-spin_j @ chir, eye(8)))
G = np.kron(eye(len(sites)), np.kron(chir, eye(8)))
col = []
for a, b in ((0, 1), (0, 2), (1, 2)):
    for matrix in p[:3 if a == 0 and b == 1 else 2]:
        v = np.zeros((3, 3), dtype=complex)
        v[np.ix_([a, b], [a, b])] = matrix
        col.append(v / 2)
col.append(np.diag([1, 1, -2]) / (2 * np.sqrt(3)))
col = np.array(col)


def close(a, b, tol=2e-11):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def su3(scale):
    d, v = np.linalg.eigh(np.einsum("a,aij->ij", rng.normal(size=8), col))
    return (v * np.exp(1j * d * scale)) @ v.conj().T


def adj(u):
    return 2 * np.einsum("aij,bji->ab", col, u @ col @ u.conj().T).real


def hop(x, mu):
    return tuple((t + (i == mu)) % 2 for i, t in enumerate(x))


def block(x):
    i = 32 * sites.index(x)
    return slice(i, i + 32)


def operator(U):
    X = 3 * eye(N, dtype=complex)
    gap = 0
    for (x, mu), u in U.items():
        y = hop(x, mu)
        R = (1 - 2 * x[mu]) * adj(u)
        X[block(x), block(y)] -= np.kron((eye(4) - gamma[mu]) / 2, R)
        X[block(y), block(x)] -= np.kron((eye(4) + gamma[mu]) / 2, R.T)
        for nu in range(mu):
            face = u @ U[y, nu] @ U[hop(x, nu), mu].conj().T @ U[x, nu].conj().T
            gap = max(gap, np.linalg.norm(eye(3) - face))
    if gap >= 1 / 240:
        raise ValueError("fixture outside guaranteed positive collar")
    H = G @ X
    close(H, H.conj().T)
    eig, v = np.linalg.eigh(H)
    if min(eig**2) < .5 - 1e-12 or max(abs(eig)) > 7 + 1e-12:
        raise ValueError("kernel bounds")
    D = (eye(N) + G @ ((v * np.sign(eig)) @ v.conj().T)) / 2
    close(D @ G + G @ D, 2 * D @ G @ D)
    close((C @ D).T, -C @ D)
    return D


def pfaffian(M):
    M = M.copy()
    value = 1
    for k in range(0, len(M), 2):
        j = k + 1 + np.argmax(abs(M[k, k + 1:]))
        if j != k + 1:
            M[[j, k + 1]] = M[[k + 1, j]]
            M[:, [j, k + 1]] = M[:, [k + 1, j]]
            value *= -1
        pivot = M[k, k + 1]
        if abs(pivot) < 1e-13:
            return 0
        value *= pivot
        a, b = M[k:k + 2, k + 2:]
        out = np.outer(a, b)
        M[k + 2:, k + 2:] -= (out - out.T) / pivot
    return value


def run():
    close(np.linalg.multi_dot(gamma), chir)
    close(adj(eye(3)), eye(8))
    close(pfaffian(C), 1)
    U = {(x, mu): su3(.00012) for x in sites for mu in range(4)}
    D = operator(U)
    g = {x: su3(1) for x in sites}
    Q = np.zeros_like(G)
    for x in sites:
        Q[block(x), block(x)] = np.kron(eye(4), adj(g[x]))
    V = {(x, mu): g[x] @ u @ g[hop(x, mu)].conj().T for (x, mu), u in U.items()}
    close(operator(V), Q @ D @ Q.T)
    for m in (0, .1, 1.5):
        M = C @ (m * eye(N) + (1 - m) * D)
        pf = pfaffian(M)
        if pf.real <= 0 or abs(pf.imag) > 2e-10 * pf.real:
            raise ValueError("positive orientation")
        close(pf**2 / np.linalg.eigvals(M).prod(), 1)
        close(-pfaffian(M[2:, 2:]) / pf, np.linalg.inv(M)[0, 1])
    # Each AP wrap is cancelled on four real off-diagonal colours.
    flat = {(x, mu): np.diag([-1, -1, 1]) if x[mu] else eye(3) for x, mu in U}
    A = C @ operator(flat)
    nullity = sum(np.linalg.svd(A, compute_uv=False) < 1e-11)
    if nullity != 16 or pfaffian(A) != 0:
        raise ValueError("singular sector")
    keep = np.delete(np.arange(N), [8 * s + c for s in range(4) for c in range(3, 7)])
    sat = pfaffian(A[np.ix_(keep, keep)])
    if abs(sat) < 1e-25:
        raise ValueError("missing saturation")
    print(f"OK | {N} coordinates | AP gauge covariance, GW, skew, Pfaffians, contact")
    print(f"flat sector | nullity {nullity} | |saturated minor| = {abs(sat):.9g}")


if __name__ == "__main__":
    run()
