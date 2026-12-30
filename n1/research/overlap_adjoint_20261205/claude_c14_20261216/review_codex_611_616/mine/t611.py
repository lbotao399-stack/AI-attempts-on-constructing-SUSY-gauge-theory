"""Independent check of #611 (E G'(0) E = 0, Schur bound (9)) and #612 identity (3),(5)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from lib import Lat, perturb

ext = (4, 4, 2, 2)  # time extent 4 (antiperiodic), x extent 4
lat = Lat(ext)
theta = np.array([1.05, 0.35, 0.2, 0.15])  # temporal, spatial angles
H = lat.flat(theta)
D0 = lat.overlap(H)
G0 = D0.conj().T @ D0
print("||G0 - Re D0|| =", np.linalg.norm(G0 - (D0 + D0.conj().T) / 2))
w, v = np.linalg.eigh(G0)
vs = w[0]
k = int(np.sum(np.abs(w - vs) < 1e-9))
print("lowest v*=%.10f cluster=%d next=%.10f delta=%.6f" % (vs, k, w[k], w[k] - vs))
E = v[:, :k]
# charge check: colour content of cluster (q=+-1 only => no sigma_3-neutral component)
P3 = np.kron(np.eye(lat.V), np.kron(np.diag([0, 0, 1.0]), np.eye(4)))
print("neutral weight in cluster:", np.real(np.trace(E.conj().T @ P3 @ E)))

rng = np.random.default_rng(7)
def rand_B(remove_cartan_zero=True):
    B = {key: rng.normal(size=3) / 4 for key in H}
    if remove_cartan_zero:
        for mu in range(4):
            m = np.mean([B[(s, mu)][2] for s in lat.sites])
            for s in lat.sites:
                B[(s, mu)][2] -= m
    return B

def Gof(U):
    D = lat.overlap(U)
    return D.conj().T @ D

for trial in range(2):
    B = rand_B(True)
    out = []
    for eps in (4e-3, 2e-3, 1e-3):
        G1 = (Gof(perturb(H, B, eps)) - Gof(perturb(H, B, -eps))) / (2 * eps)
        out.append((eps, np.linalg.norm(E.conj().T @ G1 @ E, 2), np.linalg.norm(G1, 2)))
    print("non-toron trial", trial, ["eps=%.0e |EG1E|=%.3e |G1|=%.3f" % o for o in out])
Bt = {key: np.array([0, 0, 0.25 if key[1] == 0 else 0.0]) for key in H}
eps = 1e-4
G1 = (Gof(perturb(H, Bt, eps)) - Gof(perturb(H, Bt, -eps))) / (2 * eps)
print("constant temporal Cartan: |EG1E| = %.4e" % np.linalg.norm(E.conj().T @ G1 @ E, 2))

# Schur bound (9): |v(t)-v*| <= t^2||R|| + (4/delta)||tG1+t^2R||^2 , valid if ||P||<=delta/4
B = rand_B(True)
delta = w[k] - vs
eps = 1e-4
G1 = (Gof(perturb(H, B, eps)) - Gof(perturb(H, B, -eps))) / (2 * eps)
for t in (0.02, 0.05, 0.1):
    Gt = Gof(perturb(H, B, t))
    P = Gt - G0
    R = (P - t * G1) / t ** 2
    nP = np.linalg.norm(P, 2)
    wt = np.linalg.eigvalsh(Gt)[:k]
    lhs = np.max(np.abs(wt - vs))
    rhs = t * t * np.linalg.norm(R, 2) + 4 / delta * nP ** 2
    print("t=%.2f ||P||=%.4e (delta/4=%.4e) max|v-v*|=%.4e bound=%.4e ok=%s" % (t, nP, delta / 4, lhs, rhs, (nP <= delta / 4) <= (lhs <= rhs)))

# #612 identity: S = x^2 ||Q K||_HS^2 = x^2 sum (1-v)/v tau_v, and x^2||Y||_HS^2 <= S
U = perturb(H, rand_B(False), 1.0)
D = lat.overlap(U)
Q = lat.source(U, 2)
print("||QQ*-1|| =", np.linalg.norm(Q @ Q.conj().T - np.eye(Q.shape[0])))
Di = np.linalg.inv(D)
K = Di - np.eye(lat.dim)
x = 0.4
S1 = x * x * np.linalg.norm(Q @ K, 'fro') ** 2
gv, gw = np.linalg.eigh(D.conj().T @ D)
P = Q.conj().T @ Q
tau = np.real(np.einsum('ij,ik,kj->j', gw.conj(), P, gw))
mask = (gv > 1e-12) & (gv < 1 - 1e-12)
S2 = x * x * np.sum(((1 - gv) / gv * tau)[mask])
Y = Q @ ((Di - Di.conj().T) / 2j) @ Q.conj().T
print("#612: ||K+K*||=%.2e S(direct)=%.10f S(spectral)=%.10f x^2||Y||_HS^2=%.6f x^2||Y||op^2=%.6f" % (
    np.linalg.norm(K + K.conj().T), S1, S2, x * x * np.linalg.norm(Y, 'fro') ** 2, x * x * np.linalg.norm(Y, 2) ** 2))
