"""Check physical AP reflection and the octet block on all 81 sites."""
import numpy as np
from finite import C, G, adj, chir, close, eye, gamma, operator, pfaffian, sites, spin_j, su3, block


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


def axial_transport():
    # Direct Berezin check of the left-derivative coarse axial Ward transport in block §3.
    chir_r = chir.real
    c4 = (-spin_j @ chir_r).real
    a_so = np.array([[0., .3, .4, .2], [-.3, 0., -.2, .4], [-.4, .2, 0., -.3], [-.2, -.4, .3, 0.]])
    a_sym = (a_so - c4 @ a_so @ c4) / 2
    eig_a, v_a = np.linalg.eigh(1j * a_sym)
    rot = ((v_a * np.exp(-1j * eig_a)) @ v_a.conj().T).real
    close(rot.T @ rot, eye(4))
    close(rot.T @ c4 @ rot, c4)
    h_raw = np.array([[.3, 0., .7, .4], [0., .3, -.4, .7], [.7, -.4, -.5, 0.], [.4, .7, 0., -.5]])
    eig_h, v_h = np.linalg.eigh(h_raw)
    for d_mat in (np.diag([0., 0., 1., 1.]), (eye(4) + chir_r @ ((v_h * np.sign(eig_h)) @ v_h.T)) / 2):
        close(d_mat @ chir_r + chir_r @ d_mat, 2 * d_mat @ chir_r @ d_mat)
        close((c4 @ d_mat).T, -c4 @ d_mat)
        s4 = chir_r @ (eye(4) - d_mat)
        nu = np.trace(s4)
        tb = rot / np.sqrt(3.)
        cb = 1. / 3.
        m = .35
        mm = c4 @ (m * eye(4) + (1 - m) * d_mat)
        basis = [eye(2), np.array([[0., 0.], [1., 0.]]), np.array([[1., 0.], [0., -1.]])]
        gens = []
        for k in range(8):
            op = np.array([[1.]])
            for j in range(8):
                op = np.kron(op, basis[2] if j < k else basis[1] if j == k else basis[0])
            gens.append(op)
        chi, lam = gens[:4], gens[4:]
        ident = eye(256)

        def quad(mat, vecs):
            out = np.zeros((256, 256))
            for a in range(4):
                for b in range(4):
                    if abs(mat[a, b]) > 1e-15:
                        out += mat[a, b] * (vecs[a] @ vecs[b])
            return out

        def exp_even(x):
            out = ident.copy()
            term = ident.copy()
            for k in range(1, 5):
                term = (term @ x) / k
                out = out + term
            return out

        diff = [chi[a] - sum(tb[a, b] * lam[b] for b in range(4)) for a in range(4)]
        kb = pfaffian(c4) * (cb ** 2) * exp_even(quad(c4, diff) / (2 * cb))
        weight = exp_even(quad(mm, lam) / 2)
        obs = ident + .7 * (lam[0] @ lam[1]) - .4 * (lam[0] @ lam[2])
        sl = [sum(s4[a, b] * lam[b] for b in range(4)) for a in range(4)]
        v_obs = .7 * (sl[0] @ lam[1] + lam[0] @ sl[1]) - .4 * (sl[0] @ lam[2] + lam[0] @ sl[2])
        defect = quad(m * c4 @ (eye(4) - d_mat) @ chir_r @ (eye(4) - d_mat), lam) - nu * ident

        def rho(expr):
            full = (kb @ weight @ expr)[:, 0]
            return np.array([full[(c_bits << 4) | 0b1111] for c_bits in range(16)])

        def left_d_chi(alpha, coeff):
            bit = 1 << (3 - alpha)
            out = np.zeros(16)
            for mask in range(16):
                if mask & bit:
                    higher = mask >> (4 - alpha)
                    sign = -1. if bin(higher).count("1") % 2 else 1.
                    out[mask ^ bit] = sign * coeff[mask]
            return out

        close(rho(ident)[0b1111], pfaffian(mm))
        lhs = rho(v_obs + defect @ obs)
        rhs = -sum(left_d_chi(a, rho(sum(tb[a, b] * sl[b] for b in range(4)) @ obs)) for a in range(4))
        close(lhs, rhs)
    print("OK | Berezin left-derivative coarse axial Ward transport sign (-sum d_chi)")


if __name__ == "__main__":
    reflection()
    contact()
    axial_transport()
