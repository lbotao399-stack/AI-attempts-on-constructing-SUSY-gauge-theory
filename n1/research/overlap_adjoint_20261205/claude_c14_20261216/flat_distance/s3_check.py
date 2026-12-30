# Validation of lin4d.py against exact dense overlap (finite differences), M=2, c=2 (N=4).  Claude Opus 5.5.
import time, numpy as np
from lin4d import Lat, G, G5, I4
t00 = time.time()
L = Lat(2, 2); N = L.N; M = L.M
print("R range: %.6f %.6f ; quadrature 1/z rel.err on [2,15]: %.2e" % (L.R.min(), L.R.max(),
      max(abs(sum(w*np.exp(-z*t) for t, w in zip(L.tq, L.wq))*z - 1) for z in np.linspace(2, 15, 400))))
rng = np.random.default_rng(1)
a = L.landau_field(rng)
div = sum(a[mu] - np.roll(a[mu], 1, axis=mu) for mu in range(4))   # lattice d^+ a
ap = L.tree_gauge(a)
print("Landau |div a|max = %.2e ; tree links zero: %.2e" % (np.abs(div).max(), abs(ap[0].reshape(M, 2, M, 2, M, 2, M, 2)[:, 0, :, 0, :, 0, :, 0]).max()))
# dense exact
V = N**4; n = 4*V
idx = np.arange(V).reshape(N, N, N, N)
def dense_DW(ap_eps):
    D = np.zeros((n, n), complex)
    for xs in np.ndindex(N, N, N, N):
        i = idx[xs]
        D[4*i:4*i+4, 4*i:4*i+4] += 3.0*I4          # 4 + m, m=-1
        for mu in range(4):
            y = list(xs); y[mu] = (y[mu] + 1) % N; j = idx[tuple(y)]
            ph = L.ph[mu]
            D[4*i:4*i+4, 4*j:4*j+4] += -0.5*(I4 - G[mu])*np.exp(1j*ap_eps[mu][xs])*ph
            z = list(xs); z[mu] = (z[mu] - 1) % N; k = idx[tuple(z)]
            D[4*i:4*i+4, 4*k:4*k+4] += -0.5*(I4 + G[mu])*np.exp(-1j*ap_eps[mu][tuple(z)])*np.conj(ph)
    return D
g5 = np.kron(np.eye(V), G5)
Qd = np.zeros((4*M**4, n), complex)
for j in range(4*M**4):
    v = np.zeros(4*M**4, complex); v[j] = 1
    Qd[j] = np.conj(L.Qh(v.reshape(M, M, M, M, 4)).reshape(-1))
print("Q Q^* = 1: %.2e" % np.abs(Qd @ Qd.conj().T - np.eye(4*M**4)).max())
def exact_A(ap_eps):
    H = g5 @ dense_DW(ap_eps); H = 0.5*(H + H.conj().T)
    e, U = np.linalg.eigh(H)
    D = 0.5*(np.eye(n) + g5 @ ((U*np.sign(e)) @ U.conj().T))
    Di = np.linalg.inv(D)
    Y = Qd @ ((Di - Di.conj().T)/(2j)) @ Qd.conj().T; Y = 0.5*(Y + Y.conj().T)
    return np.linalg.inv(np.eye(Y.shape[0]) + 1j*L.x*Y), Y, np.abs(e).min()
A0, Y0, gap0 = exact_A(0*ap)
Y0n = L.Y0_dense()
print("Y0 dense vs Fourier pipeline: %.2e ; min|H0| = %.4f" % (np.abs(Y0 - Y0n).max(), gap0))
eps = 1e-4
Ap, Yp, _ = exact_A(eps*ap); Am, Ym, _ = exact_A(-eps*ap)
dA_fd = (Ap - Am)/(2*eps); dY_fd = (Yp - Ym)/(2*eps)
nc = 4*M**4
dY = np.zeros((nc, nc), complex)
for j in range(nc):
    v = np.zeros(nc, complex); v[j] = 1; dY[:, j] = L.dY(ap, v)
dA = -1j*L.x*A0 @ dY @ A0
print("||dY_lin - dY_fd|| / ||dY_fd|| = %.2e ; ||dA_lin - dA_fd||/||dA_fd|| = %.2e ; ||dA||_op = %.4e" % (
    np.linalg.norm(dY - dY_fd, 2)/np.linalg.norm(dY_fd, 2), np.linalg.norm(dA - dA_fd, 2)/np.linalg.norm(dA_fd, 2), np.linalg.norm(dA, 2)))
# exact identity A - A' = -i x A (Y - Y') A'
print("identity A-A' = -ix A(Y-Y')A': %.2e" % np.abs((Ap - A0) - (-1j*L.x*Ap @ (Yp - Y0) @ A0)).max())
# nonlinearity at physical amplitude lam = 236193.3 and lam_min = 57597
for lam in (236193.3, 57597.0):
    Al, _, _ = exact_A(ap/np.sqrt(lam))
    print("lam=%.1f: ||A-A0||_op exact = %.4e, linear = %.4e, rel.diff = %.2e" % (lam, np.linalg.norm(Al - A0, 2), np.linalg.norm(dA, 2)/np.sqrt(lam), np.linalg.norm(Al - A0 - dA/np.sqrt(lam), 2)/np.linalg.norm(Al - A0, 2)))
print("time %.1f s" % (time.time() - t00))
