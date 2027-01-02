"""Check physical AP reflection and the octet block on all 81 sites."""
import numpy as np
from finite import C, G, adj, chir, close, eye, gamma, operator, sites, spin_j, su3, block


def reflection():
    U = {(x, j): su3(.00012) for x in sites for j in range(4)}
    V = {}
    S = np.zeros_like(C)
    for x in sites:
        y = x[:3] + (1 - x[3],)
        S[block(x), block(y)] = np.kron(-spin_j @ chir @ gamma[3], eye(8))
        for j in range(3):
            V[x, j] = U[y, j]
        V[x, 3] = U[x, 3].conj().T
    M = C @ operator(U)
    close(C @ operator(V), -S.T @ M.conj() @ S)
    close(S @ S, eye(len(C)))
    close(S @ C @ S.T, -C)
    D = -C @ M
    L = np.block([[G @ (eye(len(C)) - D), G], [G @ D, np.zeros_like(G)]])
    Z = np.zeros_like(C)
    A = np.block([[M, Z], [Z, -C]])
    close(L.T @ A + A @ L, 0)
    print("OK | AP reflection of full Majorana form and doubled source generator")


def contact():
    # Arbitrary orthogonal adjoint transports along the cell tree.
    Q = np.concatenate([np.kron(eye(4), adj(su3(1)))/9 for _ in range(81)], axis=1)
    c = np.kron(-spin_j @ chir, eye(8))
    close(Q @ Q.T, eye(32))
    qci = (Q.reshape(32, 81, 32) @ (-c)).reshape(Q.shape)
    close(qci @ Q.T, -c)
    close(-qci @ Q.T/6 + c/3, c/2)
    for j in range(1, 10):
        weights = np.tril(np.ones((j, j)))
        i, k = np.indices((j, j))
        weights *= 3.**(-(i-k)/2)/np.sqrt(3)
        cov = weights @ weights.T
        close(cov, (1-3.**(-np.minimum(i+1, k+1)))/2 * 3.**(-abs(i-k)/2))
    print("OK | 32 x 2592 cell coisometry, reference stationarity and 1–9 scale contacts")


if __name__ == "__main__":
    reflection()
    contact()
