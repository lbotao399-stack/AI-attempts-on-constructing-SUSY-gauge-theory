# Independent check: singular-value spectrum of the terminal quadratic A at flat abelian
# SU(2) backgrounds (uniform c^4 block average, free overlap rho=1, Wilson mass -1),
# and the frame-independent Mirsky lower bound on ||A(U)-A_flat(H(U))||_HS^2 for the
# #606/#607 comparator (spatial links = 1).
import sys, numpy as np
c = int(sys.argv[1]) if len(sys.argv) > 1 else 3
N = 32 * c
x = 2.0 / (c + 1)
k = np.arange(32)
Ksp = 2 * np.pi * k / N
Kt = (2 * k + 1) * np.pi / N
m = np.arange(c)

def B2_1d(kap):
    s = np.sin(kap / 2)
    out = np.where(np.abs(s) < 1e-300, 1.0, np.sin(c * kap / 2) ** 2 / (c * c * np.where(np.abs(s) < 1e-300, 1, s) ** 2))
    return out

def usq(q, th):
    # returns |u(K)|^2 on the 32^4 coarse grid for colour charge q, fundamental angles th[0..3]
    # kappa_mu = K_mu + 2 pi m/c + 2 q th_mu / N
    kap = []
    for mu in range(4):
        base = Kt if mu == 0 else Ksp
        kap.append((base[:, None] + 2 * np.pi * m[None, :] / c + 2 * q * th[mu] / N))  # (32, c)
    out = np.empty((32, 32, 32, 32))
    for i0 in range(32):
        k0 = kap[0][i0][:, None, None, None, None, None, None, None]  # m0
        # build broadcast arrays over (m0, k1, m1, k2, m2, k3, m3)
        k1 = kap[1][None, :, :, None, None, None, None]
        k2 = kap[2][None, None, None, :, :, None, None]
        k3 = kap[3][None, None, None, None, None, :, :]
        k0 = kap[0][i0][:, None, None, None, None, None, None]
        s = [np.sin(k0), np.sin(k1), np.sin(k2), np.sin(k3)]
        w = (1 - np.cos(k0)) + (1 - np.cos(k1)) + (1 - np.cos(k2)) + (1 - np.cos(k3)) - 1
        S2 = s[0] ** 2 + s[1] ** 2 + s[2] ** 2 + s[3] ** 2
        R = np.sqrt(w * w + S2)
        wt = B2_1d(k0) * B2_1d(k1) * B2_1d(k2) * B2_1d(k3)
        den = R + w
        u2 = 0.0
        for mu in range(4):
            comp = (wt * s[mu] / den).sum(axis=(0, 2, 4, 6))  # -> (k1,k2,k3)
            u2 = u2 + comp ** 2
        out[i0] = u2
    return out

def spectrum(th):
    # distinct singular values (each with spin multiplicity 4), all three colours
    vals = []
    for q in (0, 1, -1):
        vals.append((1.0 / np.sqrt(1 + x * x * usq(q, th))).ravel())
    return np.concatenate(vals)

def check_alias():
    K = np.linspace(0.01, 0.3, 7)
    for kk in K:
        assert abs(B2_1d(kk + 2 * np.pi * m / c).sum() - 1) < 1e-12

check_alias()
s0 = spectrum([0, 0, 0, 0])
print(f"c={c} N={N} x={x:.6f} n_c/4={s0.size*4//4} (distinct values {s0.size})")
print(f"sigma_min(A_free) = {s0.min():.6f}   #601 bound (b+1)/(65b-1) = {(c+1)/(65*c-1):.6f}   1/97={1/97:.6f}")
s0s = np.sort(s0)
g_bound = 1.0 / (16 * 97 ** 2)
print(f"(5b) ceiling p g_h^2/16 < 1/(16*97^2) = {g_bound:.4e}")
for th in ([0, 0.001, 0, 0], [0, 0.01, 0, 0], [0, 0.1, 0, 0], [np.pi / 8, 0.1, 0, 0]):
    sU = spectrum(th)
    # comparator H(U): same temporal angle, spatial links = 1
    sH = spectrum([th[0], 0, 0, 0])
    mir = 4 * np.sum((np.sort(sU) - np.sort(sH)) ** 2)
    print(f"theta={th}: sigma_min(A(U))={sU.min():.6f} sigma_min(A_flat(H))={sH.min():.6f} "
          f"Mirsky 4*sum(sorted diff^2)={mir:.4e}  ratio to ceiling={mir/g_bound:.2f}")
