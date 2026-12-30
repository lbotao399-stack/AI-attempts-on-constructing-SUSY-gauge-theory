# lemma_G_multiplane.md checks (Author: Claude Opus 5.5). Kernel conventions as lemma_G_components/lg_path.py:
# Wilson r=1, mass -1, H = chir X, antiperiodic spin in direction 4, adjoint colour; U_mu(x) acts on psi(x+mu).
# Modes:
#   pb  N1,N2,N3,N4 u1,u2,u3,u4 v1,v2,v3,v4 K [idx]   pull-back path (Sec. 2): chords per plane vs bound, U(1) check, periods,
#                                                      optional index/min|H| at selected beta (idx = comma list of beta indices)
#   ab  N1,N2,N3,N4 m12,m13,m14,m23,m24,m34 [seam]     abelian constant-curvature field theta^[m] (sum of single-plane reps): index, min|H|
#   nv  N1,N2,N3,N4 a b                                naive plane-by-plane comb (plane 12 rotated by q_r, plane 13 kept in sigma_3): chords per plane
#   lb  N1,N2,N3,N4 u v K beta                         gauge-invariant lower bound on the abelian defect Delta of the pull-back field (Sec. 4)
#   tw  N1,N2,N3,N4 c1,c2,c3,c4 amp seed               N(T)-valued fields with Z_2 class c (Sec. 3): twisted H^2, path to a flat field
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import warnings
warnings.filterwarnings('ignore', message='.*encountered in matmul')  # spurious FP flags from the macOS Accelerate BLAS; residuals are printed
import numpy as np
import scipy.linalg as sla
t0 = time.time()
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); pauli = [p1, p2, p3]
Xg = 1j * p3
mode = sys.argv[1]
dims = tuple(int(a) for a in sys.argv[2].split(','))
Z2 = np.zeros((2, 2))
gam = [np.block([[Z2, -1j * pauli[k]], [1j * pauli[k], Z2]]) for k in range(3)] + [np.block([[Z2, I2], [I2, Z2]])]
g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
sites = list(itertools.product(*[range(a) for a in dims])); sidx = {s: i for i, s in enumerate(sites)}
V = len(sites); bs = 12; n = bs * V
chir = np.tile(np.diag(g5).real, 3 * V)
PL = list(itertools.combinations(range(4), 2))

def ex(Z):  # exp of Z in su(2) (Z^2 = -|w|^2)
    w2 = -np.real(np.trace(Z @ Z)) / 2; w = np.sqrt(max(w2, 0.0))
    return np.cos(w) * I2 + (np.sin(w) / w if w > 1e-300 else 1.0) * Z

def phi(U):  # rotation angle in [0, pi]: atan2(|vector part|, scalar part)
    a0 = np.real(U[0, 0] + U[1, 1]) / 2; vv = np.sqrt(abs(U[0, 1]) ** 2 + np.imag(U[0, 0] - U[1, 1]) ** 2 / 4)
    return float(np.arctan2(vv, a0))

def Ad(A):
    Ai = A.conj().T
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)]).real

def shift(s, mu, d=1):
    t = list(s); t[mu] = (t[mu] + d) % dims[mu]; return tuple(t)

def plaq(U, s, mu, nu):
    return U[(s, mu)] @ U[(shift(s, mu), nu)] @ U[(shift(s, nu), mu)].conj().T @ U[(s, nu)].conj().T

def plane_stats(U):  # max angle per plane
    out = {}
    for mu, nu in PL:
        out[(mu, nu)] = max(phi(plaq(U, s, mu, nu)) for s in sites)
    return out

def build(U):
    X = np.zeros((n, n), complex)
    for s in sites:
        i = sidx[s]; X[bs * i:bs * i + bs, bs * i:bs * i + bs] += 3 * np.eye(bs)
        for mu in range(4):
            t = list(s); t[mu] += 1; sg = 1.0
            if t[mu] == dims[mu]:
                t[mu] = 0
                if mu == 3: sg = -1.0
            j = sidx[tuple(t)]; R = Ad(U[(s, mu)])
            X[bs * i:bs * i + bs, bs * j:bs * j + bs] += -sg * np.kron(R, (np.eye(4) - gam[mu]) / 2)
            X[bs * j:bs * j + bs, bs * i:bs * i + bs] += -sg * np.kron(R.T, (np.eye(4) + gam[mu]) / 2)
    return X

def hspec(U):
    X = build(U); X *= chir[:, None]; X += X.conj().T; X *= 0.5
    w = sla.eigh(X, overwrite_a=True, check_finite=False, eigvals_only=True)
    return -0.5 * np.sum(np.sign(w)), np.abs(w).min()

# ---------------- pull-back of the 2D family (Sec. 2) ----------------
a_ = np.pi
def Yb(beta): return 1j * (np.cos(beta) * p3 + np.sin(beta) * p1)
def Rm(s): return ex(a_ * s * Xg)
def gm(s, beta): return ex(a_ * s * Xg) @ ex(a_ * s * Yb(beta))
def gpow(s, beta, k):
    G = I2.copy(); h = gm(s, beta) if k >= 0 else gm(s, beta).conj().T
    for _ in range(abs(k)): G = h @ G
    return G

def Wbase(s0, tau0, ds, dt, beta, K):  # transport (end <- start) in the base strip, t in [0,1]
    Y = Yb(beta)
    def M(l): return a_ * ds * ((tau0 + l * dt - 1) * Xg + (tau0 + l * dt) * Y)
    if dt == 0.0:
        T = ex(M(0.0))
    else:
        T = I2.copy(); h = 1.0 / K; c = np.sqrt(3) / 6
        for k in range(K):
            M1 = M(k * h + (0.5 - c) * h); M2 = M(k * h + (0.5 + c) * h)
            Om = 0.5 * h * (M1 + M2) + (np.sqrt(3) / 12) * h * h * (M2 @ M1 - M1 @ M2)
            T = ex(Om) @ T
    return Rm(s0 + ds) @ T @ Rm(s0).conj().T

def Wseg(y0, d, beta, K):  # transport (y0+d <- y0) on R^2, split at integer t
    t_a, t_b = y0[1], y0[1] + d[1]
    cuts = [0.0, 1.0]
    if d[1] != 0:
        lo, hi = min(t_a, t_b), max(t_a, t_b)
        for z in range(int(np.floor(lo)) + 1, int(np.ceil(hi))):
            cuts.append((z - t_a) / d[1])
    cuts = sorted(set(cuts)); W = I2.copy()
    for l0, l1 in zip(cuts[:-1], cuts[1:]):
        sa, ta = y0[0] + l0 * d[0], y0[1] + l0 * d[1]; sb, tb = y0[0] + l1 * d[0], y0[1] + l1 * d[1]
        nst = int(np.floor(0.5 * (ta + tb)))
        Wb = Wbase(sa, ta - nst, sb - sa, tb - ta, beta, K)
        W = gpow(sb, beta, nst) @ Wb @ gpow(sa, beta, -nst) @ W
    return W

def pbfield(u, v, beta, K):
    A = [(u[m] / dims[m], v[m] / dims[m]) for m in range(4)]
    def yh(s): return (sum(s[m] * A[m][0] for m in range(4)), sum(s[m] * A[m][1] for m in range(4)))
    U = {}
    for s in sites:
        y0 = yh(s)
        for mu in range(4):
            W = Wseg(y0, A[mu], beta, K)
            G = gpow(yh(shift(s, mu))[0], beta, v[mu]) if s[mu] == dims[mu] - 1 else I2
            U[(s, mu)] = W.conj().T @ G
    return U

def periods(U):  # U(1) field: sum of principal angles over the coordinate 2-torus through 0, per plane
    out = {}
    for mu, nu in PL:
        tot = 0.0
        for xm in range(dims[mu]):
            for xn in range(dims[nu]):
                s = [0, 0, 0, 0]; s[mu] = xm; s[nu] = xn
                P = plaq(U, tuple(s), mu, nu); tot += np.angle(P[0, 0])
        out[(mu, nu)] = tot / (2 * np.pi)
    return out

def mag_offdiag(U): return max(abs(M[0, 1]) for M in U.values())

if mode == 'pb':
    u = [int(a) for a in sys.argv[3].split(',')]; v = [int(a) for a in sys.argv[4].split(',')]; K = int(sys.argv[5])
    sel = [int(a) for a in sys.argv[6].split(',')] if len(sys.argv) > 6 else []
    m = {(mu, nu): u[mu] * v[nu] - u[nu] * v[mu] for mu, nu in PL}
    Fm = {p: 2 * np.pi * abs(m[p]) / (dims[p[0]] * dims[p[1]]) for p in PL}
    pf = m[(0, 1)] * m[(2, 3)] - m[(0, 2)] * m[(1, 3)] + m[(0, 3)] * m[(1, 2)]
    print(f"## lg2.py pb dims={dims} u={u} v={v} K={K}; m(12,13,14,23,24,34)={[m[p] for p in PL]} Pf={pf}; |F^[m]|={[round(Fm[p],6) for p in PL]}", flush=True)
    betas = [0.0, np.pi / 8, np.pi / 4, 3 * np.pi / 8, np.pi / 2, 5 * np.pi / 8, 3 * np.pi / 4, 7 * np.pi / 8, np.pi]
    for ib, b in enumerate(betas):
        U = pbfield(u, v, b, K)
        st = plane_stats(U)
        worst = max(st[p] - np.cos(b / 2) * Fm[p] for p in PL)
        line = f"beta={b:.6f} cos(b/2)={np.cos(b/2):.6f} max angle per plane=[" + ", ".join(f"{st[p]:.6e}" for p in PL) + "]"
        line += f" max_p(angle - cos(b/2)|F^[m]|)={worst:+.2e} max chord={2*np.sin(max(st.values())/2):.6e}"
        if ib == 0:
            line += f" offdiag={mag_offdiag(U):.1e} periods=[" + ", ".join(f"{x:+.6f}" for x in periods(U).values()) + "]"
        if b == np.pi:
            line += f" max|U-1|={max(np.abs(M - I2).max() for M in U.values()):.1e}"
        if ib in sel:
            nu_, mh = hspec(U); line += f" index={nu_:+.0f} min|H|={mh:.5f}"
        print(line + f"  [t={time.time()-t0:.1f}s]", flush=True)
    if K > 0:
        U1 = pbfield(u, v, np.pi / 2, K); U2 = pbfield(u, v, np.pi / 2, 2 * K)
        print(f"Magnus check beta=pi/2: max link difference K vs 2K = {max(np.abs(U1[k]-U2[k]).max() for k in U1):.2e}  [t={time.time()-t0:.1f}s]", flush=True)

def single_plane(mu, nu, mm):  # theta^[m] for plane (mu,nu): theta_mu = -2 pi m x_nu/(N_mu N_nu); theta_nu = (2 pi m x_mu/N_mu) 1{x_nu = N_nu-1}
    th = {}
    for s in sites:
        for r in range(4): th[(s, r)] = 0.0
        th[(s, mu)] = -2 * np.pi * mm * s[nu] / (dims[mu] * dims[nu])
        th[(s, nu)] = (2 * np.pi * mm * s[mu] / dims[mu]) if s[nu] == dims[nu] - 1 else 0.0
    return th

if mode == 'ab':
    mv = [int(a) for a in sys.argv[3].split(',')]; seam = sys.argv[4] if len(sys.argv) > 4 else 'none'
    m = dict(zip(PL, mv)); pf = m[(0, 1)] * m[(2, 3)] - m[(0, 2)] * m[(1, 3)] + m[(0, 3)] * m[(1, 2)]
    th = {k: 0.0 for k in [(s, r) for s in sites for r in range(4)]}
    for p in PL:
        if m[p] != 0:
            sp = single_plane(p[0], p[1], m[p])
            for k in th: th[k] += sp[k]
    U = {k: ex(1j * th[k] * p3) for k in th}
    if seam == 'hol':  # generic constant U(1) holonomy twist (commutes, plaquettes unchanged)
        hh = [0.31, 0.17, 0.23, 0.41]
        for s in sites:
            for r in range(4):
                if s[r] == dims[r] - 1: U[(s, r)] = U[(s, r)] @ ex(1j * hh[r] * p3)
    st = plane_stats(U); per = periods(U)
    print(f"## lg2.py ab dims={dims} m={mv} Pf={pf} seam={seam}: max angle per plane=[" + ", ".join(f"{st[p]:.6f}" for p in PL) + "] periods=["
          + ", ".join(f"{x:+.4f}" for x in per.values()) + f"]  [t={time.time()-t0:.1f}s]", flush=True)
    nu_, mh = hspec(U)
    print(f"index={nu_:+.0f} min|H|={mh:.5f} 8Pf={8*pf}  [t={time.time()-t0:.1f}s]", flush=True)

if mode == 'nv':
    A, B = int(sys.argv[3]), int(sys.argv[4])  # m12 = A, m13 = B
    N1, N2, N3, N4 = dims
    def qr(r, ph):
        return (np.cos(r) ** 2 + np.sin(r) ** 2 * np.cos(ph)) * I2 + 1j * (np.sin(r) * np.sin(ph) * p3 + np.sin(r) * np.cos(r) * (1 - np.cos(ph)) * p1)
    def comb(r):
        g_ = [qr(r, 2 * np.pi * A * k / (N1 * N2)) for k in range(N1 * N2 + 1)]
        P = [[g_[x1 * N2 + N2 - x2] @ g_[x1 * N2 + N2 - x2 - 1].conj().T for x2 in range(N2)] for x1 in range(N1)]
        U1 = [[None] * N2 for _ in range(N1)]; U2 = [[I2.copy() for _ in range(N2)] for _ in range(N1)]
        for x1 in range(N1):
            U1[x1][0] = I2.copy()
            for x2 in range(N2 - 1): U1[x1][x2 + 1] = P[x1][x2].conj().T @ U1[x1][x2]
        W = I2.copy()
        for x1 in range(N1 - 1):
            Kx = I2.copy()
            for x2 in range(N2): Kx = Kx @ P[x1][x2]
            W = Kx @ W; U2[x1 + 1][N2 - 1] = W.copy()
        return U1, U2
    th13 = single_plane(0, 2, B)
    print(f"## lg2.py nv dims={dims} m12={A} m13={B}; |F_12|={2*np.pi*A/(N1*N2):.6f} |F_13|={2*np.pi*B/(N1*N3):.6f}", flush=True)
    for r in [np.pi / 2, 1.4, 1.2, np.pi / 4, 0.4, 0.0]:
        C1, C2 = comb(r); U = {}
        for s in sites:
            U[(s, 0)] = C1[s[0]][s[1]] @ ex(1j * th13[(s, 0)] * p3); U[(s, 1)] = C2[s[0]][s[1]]
            U[(s, 2)] = ex(1j * th13[(s, 2)] * p3); U[(s, 3)] = I2.copy()
        st = plane_stats(U)
        print(f"r={r:.6f} max angle per plane=[" + ", ".join(f"{st[p]:.6f}" for p in PL) + f"] max chord={2*np.sin(max(st.values())/2):.6f}  [t={time.time()-t0:.1f}s]", flush=True)

if mode == 'lb':  # gauge-invariant lower bound on Delta(U) = min_gauge max_l dist(U_l, T) for the pull-back field (Sec. 4)
    u = [int(a) for a in sys.argv[3].split(',')]; v = [int(a) for a in sys.argv[4].split(',')]; K = int(sys.argv[5]); b = float(sys.argv[6])
    U = pbfield(u, v, b, K); N1, N2 = dims[0], dims[1]
    st = plane_stats(U); phmax = max(st.values())
    hs = []
    for x2 in range(N2):  # loop: 0 -> (0,x2) along +2, N1 steps along +1, back along -2; length 2 x2 + N1
        H_ = I2.copy(); s = (0, 0, 0, 0)
        for _ in range(x2): H_ = H_ @ U[(s, 1)]; s = shift(s, 1)
        for _ in range(N1): H_ = H_ @ U[(s, 0)]; s = shift(s, 0)
        for _ in range(x2): s = shift(s, 1, -1); H_ = H_ @ U[(s, 1)].conj().T
        f = phi(H_)
        q = np.array([np.imag(H_[0, 1] + H_[1, 0]) / 2, np.real(H_[0, 1] - H_[1, 0]) / 2, np.imag(H_[0, 0] - H_[1, 1]) / 2])  # H = a0 + i q.sigma
        hs.append((x2, f, q / max(np.linalg.norm(q), 1e-300), 2 * x2 + N1))
    best = (0.0, None)
    for i in range(len(hs)):
        for j in range(i + 1, len(hs)):
            xa, fa, na, la = hs[i]; xb, fb, nb, lb_ = hs[j]
            om = np.arccos(np.clip(abs(np.dot(na, nb)), 0, 1))  # angle between axis lines, in [0, pi/2]
            lbv = min(np.arcsin(np.sin(fa) * np.sin(om / 2)) / la, np.arcsin(np.sin(fb) * np.sin(om / 2)) / lb_)
            if lbv > best[0]: best = (lbv, (xa, xb, fa, fb, om))
    slack = (2 * np.arcsin(1 / 200) - phmax) / 4
    print(f"## lg2.py lb dims={dims} u={u} v={v} beta={b:.6f}: max plaquette angle={phmax:.6e}; loop angles phi(x2)=[" + ", ".join(f"{h[1]:.4f}" for h in hs) + "]", flush=True)
    print(f"lower bound Delta >= {best[0]:.6e} (pair x2={best[1][0]},{best[1][1]}, phi={best[1][2]:.4f},{best[1][3]:.4f}, axis-line angle={best[1][4]:.4f}); retraction slack (2arcsin(1/200)-phi_max)/4 = {slack:.6e}  [t={time.time()-t0:.1f}s]", flush=True)

if mode == 'tw':  # N(T)-valued fields with Z_2 class c (Sec. 3): twisted complex, H^2_w, explicit path to a flat field
    c = [int(a) for a in sys.argv[3].split(',')]; amp = float(sys.argv[4]); seed = int(sys.argv[5])
    rng = np.random.default_rng(seed); jq = 1j * p1
    links = [(s, mu) for s in sites for mu in range(4)]; lidx = {l: i for i, l in enumerate(links)}
    plq = [(s, mu, nu) for s in sites for mu, nu in PL]; cub = [(s,) + t for s in sites for t in itertools.combinations(range(4), 3)]
    eps = {(s, mu): (1 if (c[mu] and s[mu] == dims[mu] - 1) else 0) for s, mu in links}
    sg = {l: (-1.0) ** eps[l] for l in links}
    d1 = np.zeros((len(plq), len(links))); pidx = {}
    for i, (s, mu, nu) in enumerate(plq):
        pidx[(s, mu, nu)] = i
        sa, sb = sg[(s, mu)], sg[(s, nu)]  # U_p = exp(i sigma_3 [sa th_mu(x) + sa sb th_nu(x+mu) - sa sb th_mu(x+nu) - sb th_nu(x)])
        d1[i, lidx[(s, mu)]] += sa; d1[i, lidx[(shift(s, mu), nu)]] += sa * sb
        d1[i, lidx[(shift(s, nu), mu)]] -= sa * sb; d1[i, lidx[(s, nu)]] -= sb
    d2 = np.zeros((len(cub), len(plq)))
    wdev = 0.0
    for i, (s, mu, nu, rho) in enumerate(cub):  # cube row: the left null vector of the six face rows of d1 (Bianchi identity), entries +-1
        fl = [pidx[(s, nu, rho)], pidx[(shift(s, mu), nu, rho)], pidx[(s, mu, rho)], pidx[(shift(s, nu), mu, rho)], pidx[(s, mu, nu)], pidx[(shift(s, rho), mu, nu)]]
        _, sv, vt = np.linalg.svd(d1[fl].T); w = vt[-1] / np.abs(vt[-1]).max(); w = w * np.sign(w[0])
        wdev = max(wdev, np.abs(np.abs(w) - 1).max(), sv[-2] < 1e-9)
        d2[i, fl] = np.round(w)
    r1 = np.linalg.matrix_rank(d1); r2 = np.linalg.matrix_rank(d2)
    print(f"## lg2.py tw dims={dims} c={c} amp={amp} seed={seed}: cube null vectors max||w|-1|={wdev:.1e}; |d2 d1|_max={np.abs(d2 @ d1).max():.1e}; rank d1={r1}, rank d2={r2}, dim H^2_w = {len(plq)-r2-r1}  [t={time.time()-t0:.1f}s]", flush=True)
    chi = rng.uniform(-np.pi, np.pi, V); chis = {s: chi[sidx[s]] for s in sites}
    th = {}
    for s, mu in links:  # twisted-exact large part d_w chi (flat) + small random part
        th[(s, mu)] = chis[shift(s, mu)] - sg[(s, mu)] * chis[s] + amp * rng.standard_normal()
    def fieldtw(th_):
        return {l: (np.linalg.matrix_power(jq, eps[l]) @ ex(1j * th_[l] * p3)) for l in links}
    thv = np.array([th[l] for l in links]); dth = d1 @ thv
    U = fieldtw(th)
    Fp = np.array([np.angle(plaq(U, s, mu, nu)[0, 0]) for (s, mu, nu) in plq])
    offd = max(abs(plaq(U, s, mu, nu)[0, 1]) for (s, mu, nu) in plq)
    kk = (dth - Fp) / (2 * np.pi)
    print(f"plaquettes in T: max|offdiag|={offd:.1e}; (d_w theta - F)/2pi integer: max dev={np.abs(kk-np.round(kk)).max():.1e}; max|F|={np.abs(Fp).max():.6f}; |d_w F|_max={np.abs(d2 @ Fp).max():.1e}", flush=True)
    a, *_ = np.linalg.lstsq(d1, Fp, rcond=None)
    print(f"F = d_w a: residual {np.abs(d1 @ a - Fp).max():.1e}", flush=True)
    psi = thv - a
    for t in [1.0, 0.75, 0.5, 0.25, 0.0]:
        tht = {l: psi[lidx[l]] + t * a[lidx[l]] for l in links}
        Ut = fieldtw(tht); st = plane_stats(Ut); mx = max(st.values())
        nu_, mh = hspec(Ut)
        print(f"t={t:.2f}: max plaquette angle={mx:.6e} (t max|F|={t*np.abs(Fp).max():.6e}) index={nu_:+.0f} min|H|={mh:.5f}  [t={time.time()-t0:.1f}s]", flush=True)
