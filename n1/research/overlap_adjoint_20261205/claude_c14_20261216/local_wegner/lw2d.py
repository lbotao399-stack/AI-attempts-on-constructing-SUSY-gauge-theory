# 2D SU(2) adjoint overlap toy: local spectral data at the ACTUAL field U (Lemma L' base point),
# quenched toy ensemble (flat commuting holonomies + iid Lie-algebra noise, hard collar ||1-U_p||<1/120)
# and its p_0-reweighting (mu_0 toy).  Wilson r=1, mass -1, gamma=(s1,s2), chir=s3, spin antiperiodic in dir 2.
# Usage: python3 -I -B lw2d.py stats L nsamp seed noise
#        python3 -I -B lw2d.py check L seed noise nconf ndir nc
import sys, time, warnings, numpy as np
warnings.filterwarnings("ignore", category=RuntimeWarning, message=".*encountered in matmul")
t0 = time.time()
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.diag([1., -1.]).astype(complex)
SIG = [s1, s2, s3]; I2 = np.eye(2)
K0 = 6.0; RF = 2*np.arcsin(1/120.); X = K0*np.tan(RF); EPS_S = 2*X/(1-X); EPS_P = EPS_S + 2*np.sin(RF)
RD4 = 6/4.  # r_Delta/4 in 2D

def su2(z):  # exp(i z.sigma), z real 3-vector
    a = np.linalg.norm(z)
    if a == 0: return np.eye(2, dtype=complex)
    n = z/a
    return np.cos(a)*np.eye(2) + 1j*np.sin(a)*(n[0]*s1 + n[1]*s2 + n[2]*s3)

def adj(Z):  # Ad Z_ab = 1/2 tr(s_a Z s_b Z^{-1}); holomorphic in Z
    Zi = np.linalg.inv(Z)
    return np.array([[0.5*np.trace(SIG[a] @ Z @ SIG[b] @ Zi) for b in range(3)] for a in range(3)])

class Lat:
    def __init__(s, L):
        s.L = L; s.V = L*L; s.n = 6*s.V
        s.chir = np.kron(np.eye(s.V), np.kron(s3, np.eye(3)))
    def i(s, x1, x2): return ((x1 % s.L)*s.L + (x2 % s.L))
    def X(s, R):  # R[mu][x1][x2] = 3x3 (complex allowed); backward hop uses R^T
        L = s.L; n = s.n; M = np.zeros((n, n), complex)
        Pm = [0.5*(I2 - g) for g in (s1, s2)]; Pp = [0.5*(I2 + g) for g in (s1, s2)]
        for x1 in range(L):
            for x2 in range(L):
                a = s.i(x1, x2); M[6*a:6*a+6, 6*a:6*a+6] += np.eye(6)  # (d-1)=1
                for mu, (d1, d2) in enumerate([(1, 0), (0, 1)]):
                    y1, y2 = x1+d1, x2+d2; b = s.i(y1, y2)
                    ph = -1.0 if (mu == 1 and y2 == L) else 1.0
                    r = R[mu][x1][x2]
                    M[6*a:6*a+6, 6*b:6*b+6] += -ph*np.kron(Pm[mu], r)
                    M[6*b:6*b+6, 6*a:6*a+6] += -ph*np.kron(Pp[mu], r.T)
        return M
    def Pe(s, x1, x2, mu):
        d = [(1, 0), (0, 1)][mu]; a = s.i(x1, x2); b = s.i(x1+d[0], x2+d[1])
        return np.r_[np.arange(6*a, 6*a+6), np.arange(6*b, 6*b+6)]

def plaq(U, L):
    m = 0.
    for x1 in range(L):
        for x2 in range(L):
            P = U[0][x1][x2] @ U[1][(x1+1) % L][x2] @ U[0][x1][(x2+1) % L].conj().T @ U[1][x1][x2].conj().T
            m = max(m, np.linalg.norm(np.eye(2) - P, 2))
    return m

def field(L, rng, noise, th=None, nvec=None):
    if th is None: th = rng.uniform(0, 2*np.pi, 2)
    if nvec is None: nvec = rng.normal(size=3); nvec /= np.linalg.norm(nvec)
    h = [su2(th[0]*nvec), su2(th[1]*nvec)]
    for _ in range(200):
        U = [[[None]*L for _ in range(L)] for _ in range(2)]
        for x1 in range(L):
            for x2 in range(L):
                for mu in range(2):
                    base = h[mu] if ((mu == 0 and x1 == L-1) or (mu == 1 and x2 == L-1)) else np.eye(2)
                    U[mu][x1][x2] = su2(rng.normal(0, noise, 3)) @ base
        if plaq(U, L) < 1/120.: return U, th, nvec
    raise RuntimeError('collar')

def spec(lat, U):
    L = lat.L
    R = [[[adj(U[mu][x1][x2]).real for x2 in range(L)] for x1 in range(L)] for mu in range(2)]
    H = lat.chir @ lat.X(R); H = 0.5*(H + H.conj().T)
    lam, VH = np.linalg.eigh(H)
    S = (VH*np.sign(lam)) @ VH.conj().T
    D = 0.5*(np.eye(lat.n) + lat.chir @ S)
    v, VD = np.linalg.eigh(D.conj().T @ D); v = np.clip(v, 0, None)
    return R, H, lam, VH, D, v, VD

def groups(v, tol=1e-10):
    g = []; cur = [0]
    for j in range(1, len(v)):
        if v[j] - v[cur[0]] < tol*(1+0*v[j]) : cur.append(j)
        else: g.append(cur); cur = [j]
    g.append(cur); return g

def local(lat, lam, VH, v, VD, x1, x2, mu, gr):
    P = lat.Pe(x1, x2, mu); Ve = VH[P, :]
    M = Ve.conj().T @ Ve
    sg = np.sign(lam); al = np.abs(lam)
    K = (sg[:, None] == sg[None, :]) / (al[:, None] + al[None, :])
    A = 2*K*M
    B = VH.conj().T @ VD
    w = np.real(np.einsum('ai,ai->i', B.conj(), A @ B))
    W = np.array([w[gi].sum() for gi in gr]); sig = np.array([np.sqrt(v[gi].mean()) for gi in gr])
    mult = np.array([len(gi) for gi in gr])
    return W, sig, mult, np.sum(1/al[None, :]*np.abs(Ve)**2)

def bounds(W, sig, mult, g):
    c = EPS_P*g/(g - EPS_P)
    r = W/sig; Gp = r.sum(); Lam = np.log1p(0.5*c*Gp)
    t12 = np.minimum(mult*Lam, RD4*c*r); sat = (RD4*c*r > mult*Lam)
    o = np.argsort(-r); rs = r[o]; ms = mult[o]
    T = np.cumsum(rs[::-1])[::-1]; T = np.r_[T, 0.]
    best = RD4*c*T[0]; acc = 0.
    for k in range(1, min(len(rs), 60)+1):
        acc += ms[k-1]*np.log1p(0.5*c*T[k-1]); best = min(best, acc + RD4*c*T[k])
    return dict(c=c, Gp=Gp, Lam=Lam, L12=t12.sum(), Ls=best, nsat=int(sat.sum()), dsat=int(mult[sat].sum()),
                rmax=rs[0], lin=(RD4*c*r[~sat]).sum())

def stats(L, ns, seed, noise, win=0.):
    rng = np.random.default_rng(seed); lat = Lat(L)
    links = [(L//2, L//2, 0), (L//2, L//2, 1)]
    rows = []
    for s in range(ns):
        thw = None if win == 0 else np.array([0., np.pi/2]) + rng.uniform(-win, win, 2)
        U, th, nv = field(L, rng, noise, thw)
        R, H, lam, VH, D, v, VD = spec(lat, U)
        g = np.abs(lam).min(); gr = groups(v)
        lp0 = 0.25*np.sum(np.log(np.maximum(v, 1e-300)))  # log|det D|^{1/2} = 1/4 sum log v_j (v_j = s_j^2)
        mults = np.bincount([len(x) for x in gr])
        row = [th[0], th[1], g, lp0, np.sqrt(v[0]), len(gr), int(np.argmax(mults))]
        for (x1, x2, mu) in links:
            W, sg, mu_, trq = local(lat, lam, VH, v, VD, x1, x2, mu, gr)
            b = bounds(W, sg, mu_, g)
            row += [b['Gp'], b['Lam'], b['L12'], b['Ls'], b['nsat'], b['dsat'], b['rmax'], b['lin'], abs(W.sum()-trq)]
        rows.append(row)
    A = np.array(rows)
    return A

def summarize(A, L, tag):
    lp = A[:, 3]; w = np.exp(lp - lp.max()); w /= w.sum(); u = np.ones(len(w))/len(w)
    ess = 1/np.sum(w**2)
    print(f'[{tag}] L={L} V={L*L} nsamp={len(A)} ESS(mu0)={ess:.1f} min g={A[:,2].min():.4f} '
          f'mult(mode)={int(np.median(A[:,6]))} max|sum W - tr(P|H|^-1)|={max(A[:,15].max(),A[:,24].max()):.2e}')
    print(f'  sigma_min*V quantiles q(0.01,0.1,0.5): quenched {np.quantile(A[:,4]*L*L,[0.01,0.1,0.5]).round(4)}')
    def wq(x, w, qs):
        o = np.argsort(x); cw = np.cumsum(w[o]); return [x[o][np.searchsorted(cw, q)] for q in qs]
    print(f'                                     mu0     {np.round(wq(A[:,4]*L*L,w,[0.01,0.1,0.5]),4)}')
    for li, name in enumerate(['e=dir1', 'e=dir2']):
        o = 7 + 9*li
        Gp, Lam, L12, Ls, ns, ds, rmax, lin = [A[:, o+k] for k in range(8)]
        print(f'  link {name}:')
        for lab, ww in (('quenched', u), ('mu0', w)):
            pN = [np.sum(ww[ns >= k]) for k in (1, 2, 3)]
            print(f'    {lab:8s} P(N_e>=1,2,3)={pN[0]:.3e},{pN[1]:.3e},{pN[2]:.3e}  '
                  f'E[G\']={np.sum(ww*Gp):.4f} E[L12]={np.sum(ww*L12):.4f} E[L*]={np.sum(ww*Ls):.4f} '
                  f'max L12={L12[ww>0].max():.3f} max L*={Ls[ww>0].max():.3f} E r_max={np.sum(ww*rmax):.3f}')
            for t in (0.5, 1., 2., 8.):
                m1 = np.sum(ww*np.exp(t*(L12 - L12.min()))); m2 = np.sum(ww*np.exp(t*(Ls - Ls.min())))
                print(f'       t={t:4.1f}: log E e^(t L12)={np.log(m1)+t*L12.min():.4f}  log E e^(t L*)={np.log(m2)+t*Ls.min():.4f}')
        # tail of L* vs exp: quenched
        med = np.median(Ls)
        for b in (1., 2., 4., 8., 16.):
            print(f'    P(L*-med>{b:4.0f}) (med={med:.3f}): quenched {np.mean(Ls-med>b):.3e}  mu0 {np.sum(w[Ls-med>b]):.3e}')
        for x in (10., 30., 100., 300., 1000.):
            print(f'    P(r_max>{x:6.0f}): quenched {np.mean(rmax>x):.3e}  mu0 {np.sum(w[rmax>x]):.3e}')

def check(L, seed, noise, nconf, ndir, nc):
    # Lemma L at an arbitrary base point U (not the maximiser): log|F(Z)/F(U)| <= bound(U), Z=(1+i tau th.sigma)U, |tau|=X
    rng = np.random.default_rng(seed); lat = Lat(L)
    x1, x2, mu = L//2, L//2, 1
    for ci in range(nconf):
        th = np.array([0.0, np.pi/2]) if ci == 0 else None
        nv = np.array([0., 0., 1.]) if ci == 0 else None
        U, th, nv = field(L, rng, noise, th, nv)
        R, H, lam, VH, D, v, VD = spec(lat, U)
        g = np.abs(lam).min(); gr = groups(v)
        W, sg, mu_, trq = local(lat, lam, VH, v, VD, x1, x2, mu, gr)
        c = EPS_S*g/(g - EPS_S); r = W/sg; Gp = r.sum(); Lam = np.log1p(0.5*c*Gp)
        L12 = np.minimum(mu_*Lam, RD4*c*r).sum()
        ld0 = np.linalg.slogdet(D)[1]
        worst = -np.inf; maxeps = 0.
        for k in range(ndir):
            d = rng.normal(size=3); d /= np.linalg.norm(d)
            for j in range(nc):
                tau = X*np.exp(2j*np.pi*j/nc)
                Z = (np.eye(2) + 1j*tau*(d[0]*s1 + d[1]*s2 + d[2]*s3)) @ U[mu][x1][x2]
                RZ = [[[R[m][a][b] for b in range(L)] for a in range(L)] for m in range(2)]
                RZ[mu][x1][x2] = adj(Z)
                maxeps = max(maxeps, np.linalg.norm(RZ[mu][x1][x2] - R[mu][x1][x2], 2))
                HZ = lat.chir @ lat.X(RZ)
                S = HZ.copy()
                for it in range(60):
                    Sn = 0.5*(S + np.linalg.inv(S))
                    if np.linalg.norm(Sn - S) < 1e-12*np.linalg.norm(S): S = Sn; break
                    S = Sn
                DZ = 0.5*(np.eye(lat.n) + lat.chir @ S)
                worst = max(worst, 0.5*(np.linalg.slogdet(DZ)[1] - ld0))
        print(f'[check] conf {ci} th=({th[0]:.4f},{th[1]:.4f}) g={g:.4f} sigma_min={np.sqrt(v[0]):.3e} '
              f'max||AdZ-AdU||={maxeps:.5f} (eps_*={EPS_S:.5f}) max log|F(Z)/F(U)|={worst:.4f} bound(1.2)={L12:.4f} '
              f'G\'={Gp:.3f} r_max={r.max():.2f} ok={worst <= L12 + 1e-9}')

if __name__ == '__main__':
    mode = sys.argv[1]
    print(f'consts: kappa0={K0} R_F={RF:.6f} x={X:.6f} eps_*={EPS_S:.6f} eps\'={EPS_P:.6f}')
    if mode == 'stats':
        L, ns, seed, noise = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
        win = float(sys.argv[6]) if len(sys.argv) > 6 else 0.
        A = stats(L, ns, seed, noise, win)
        np.save(f'lw2d_L{L}_s{seed}_n{noise:g}_w{win:g}.npy', A)
        summarize(A, L, f'noise={noise:g} hol-window={win:g}')
    elif mode == 'check':
        check(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]))
    print(f'[t={time.time()-t0:.1f}s]')
