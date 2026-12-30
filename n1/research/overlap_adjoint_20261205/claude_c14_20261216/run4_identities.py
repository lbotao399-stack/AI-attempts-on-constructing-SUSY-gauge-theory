# Finite check of: Re D^{-1} = 1; A = (1+al)(1 - al Q L^{-1} Q*) = (1 + i x Y)^{-1}, Y = Q Im(D^{-1}) Q*;
# sigma_min(A)^{-2} = 1 + x^2 ||Y||^2;  (1-x)^n det L / det D = det(1 + x^2 Y^2)^{1/2};
# log(det L_al/det D) = int_0^al Tr(Q L_m^{-1} Q*) dm.
import warnings, numpy as np
warnings.filterwarnings("ignore", message=".*encountered in matmul")  # spurious Accelerate BLAS flags; results checked
rng = np.random.default_rng(20261216)
n_f, n_c = 16, 4                                  # fine dim (even, 8+8 chiral), coarse dim (2+2 chiral)
g = np.diag([1.0]*8 + [-1.0]*8)
Hm = rng.normal(size=(n_f, n_f)) + 1j*rng.normal(size=(n_f, n_f)); Hm = (Hm + Hm.conj().T)/2
ev, W = np.linalg.eigh(Hm); sgn = W @ np.diag(np.sign(ev)) @ W.conj().T
D = (np.eye(n_f) + g @ sgn)/2
def chiral_coiso():
    Q = np.zeros((n_c, n_f), complex)
    for blk, (r0, c0) in enumerate(((0, 0), (2, 8))):
        M = rng.normal(size=(8, 2)) + 1j*rng.normal(size=(8, 2)); q, _ = np.linalg.qr(M)
        Q[r0:r0+2, c0:c0+8] = q.conj().T
    return Q
Q = chiral_coiso()
b = 3; al = 2/(b-1); x = al/(1+al)
Di = np.linalg.inv(D)
print("||Re D^-1 - 1|| =", np.linalg.norm((Di + Di.conj().T)/2 - np.eye(n_f)))
print("||QQ* - 1|| =", np.linalg.norm(Q @ Q.conj().T - np.eye(n_c)))
L = D + al*Q.conj().T @ Q
A = (1+al)*(np.eye(n_c) - al*Q @ np.linalg.inv(L) @ Q.conj().T)
Y = Q @ ((Di - Di.conj().T)/2j) @ Q.conj().T
print("||A - (1+ixY)^-1|| =", np.linalg.norm(A - np.linalg.inv(np.eye(n_c) + 1j*x*Y)))
smin = np.linalg.svd(A, compute_uv=False).min()
print("sigma_min^-2 - (1 + x^2||Y||^2) =", smin**-2 - (1 + x*x*np.linalg.norm(Y, 2)**2))
lhs = (1-x)**n_c * np.linalg.det(L)/np.linalg.det(D)
print("(1-x)^n detL/detD =", lhs, " det(1+x^2Y^2)^(1/2) =", np.sqrt(np.linalg.det(np.eye(n_c) + x*x*Y@Y).real))
ms = np.linspace(0, al, 20001)
tr = [np.trace(Q @ np.linalg.inv(D + m*Q.conj().T@Q) @ Q.conj().T) for m in ms]
integ = np.trapezoid(tr, ms) if hasattr(np, "trapezoid") else np.trapz(tr, ms)
print("log(detL/detD) =", np.log(np.linalg.det(L)/np.linalg.det(D)), " int_0^al Tr X_m dm =", integ)
