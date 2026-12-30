# 2D SU(2) adjoint overlap toy (same model as c14/W/lw2d.py: Wilson r=1, mass -1, gamma=(s1,s2), chir=s3,
# spin antiperiodic in dir 2; flat commuting seam holonomies + iid noise, hard collar ||1-U_p||<1/120).
# Modes:
#   mass L nconf seed noise win   : position-dependent mass D_M = D + 1/2{M,1-D}, M = m 1_B
#   mom  file1.npy [file2.npy ...]: mu_0-weighted moments / tail of G' from c14/W samples
import sys, time, numpy as np
t0 = time.time()
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.diag([1., -1.]).astype(complex)
SIG = [s1, s2, s3]; I2 = np.eye(2)

def su2(z):
    a = np.linalg.norm(z)
    if a == 0: return np.eye(2, dtype=complex)
    n = z/a
    return np.cos(a)*np.eye(2) + 1j*np.sin(a)*(n[0]*s1 + n[1]*s2 + n[2]*s3)

def adj(Z):
    Zi = np.linalg.inv(Z)
    return np.array([[0.5*np.trace(SIG[a] @ Z @ SIG[b] @ Zi) for b in range(3)] for a in range(3)])

def Xop(L, R):
    V = L*L; n = 6*V; M = np.zeros((n, n), complex)
    Pm = [0.5*(I2 - g) for g in (s1, s2)]; Pp = [0.5*(I2 + g) for g in (s1, s2)]
    idx = lambda a, b: (a % L)*L + (b % L)
    for x1 in range(L):
        for x2 in range(L):
            a = idx(x1, x2); M[6*a:6*a+6, 6*a:6*a+6] += np.eye(6)
            for mu, (d1, d2) in enumerate([(1, 0), (0, 1)]):
                y1, y2 = x1+d1, x2+d2; b = idx(y1, y2)
                ph = -1.0 if (mu == 1 and y2 == L) else 1.0
                r = R[mu][x1][x2]
                M[6*a:6*a+6, 6*b:6*b+6] += -ph*np.kron(Pm[mu], r)
                M[6*b:6*b+6, 6*a:6*a+6] += -ph*np.kron(Pp[mu], r.T)
    return M

def plaq(U, L):
    m = 0.
    for x1 in range(L):
        for x2 in range(L):
            P = U[0][x1][x2] @ U[1][(x1+1) % L][x2] @ U[0][x1][(x2+1) % L].conj().T @ U[1][x1][x2].conj().T
            m = max(m, np.linalg.norm(np.eye(2) - P, 2))
    return m

def field(L, rng, noise, th=None):
    if th is None: th = rng.uniform(0, 2*np.pi, 2)
    nv = rng.normal(size=3); nv /= np.linalg.norm(nv)
    h = [su2(th[0]*nv), su2(th[1]*nv)]
    for _ in range(200):
        U = [[[None]*L for _ in range(L)] for _ in range(2)]
        for x1 in range(L):
            for x2 in range(L):
                for mu in range(2):
                    base = h[mu] if ((mu == 0 and x1 == L-1) or (mu == 1 and x2 == L-1)) else np.eye(2)
                    U[mu][x1][x2] = su2(rng.normal(0, noise, 3)) @ base
        if plaq(U, L) < 1/120.: return U, th
    raise RuntimeError('collar')

def overlap(L, U):
    V = L*L; n = 6*V
    chir = np.kron(np.eye(V), np.kron(s3, np.eye(3)))
    R = [[[adj(U[mu][x1][x2]).real for x2 in range(L)] for x1 in range(L)] for mu in range(2)]
    H = chir @ Xop(L, R); H = 0.5*(H + H.conj().T)
    lam, VH = np.linalg.eigh(H)
    S = (VH*np.sign(lam)) @ VH.conj().T
    D = 0.5*(np.eye(n) + chir @ S)
    return D, lam, VH

def boxproj(L, sites):
    n = 6*L*L; p = np.zeros(n)
    for (a, b) in sites:
        i = (a % L)*L + (b % L); p[6*i:6*i+6] = 1.
    return p

def mass(L, nconf, seed, noise, win):
    rng = np.random.default_rng(seed); n = 6*L*L; I = np.eye(n)
    c = L//2
    boxes = {'site': [(c, c)], 'box2': [(c, c), (c+1, c), (c, c+1), (c+1, c+1)], 'all': [(a, b) for a in range(L) for b in range(L)]}
    print(f'[mass] L={L} n={n} nconf={nconf} seed={seed} noise={noise:g} win={win:g}')
    for ci in range(nconf):
        th = None if win == 0 else np.array([0., np.pi/2]) + rng.uniform(-win, win, 2)
        U, th = field(L, rng, noise, th)
        D, lam, VH = overlap(L, U)
        sv = np.linalg.svd(D, compute_uv=False); v = sv**2
        Di = np.linalg.inv(D); K = -1j*(Di - I)
        herm = np.linalg.norm(K - K.conj().T)/np.linalg.norm(K)
        ld0 = np.linalg.slogdet(D)
        w = (1 - v)/v
        line = f'  conf {ci} th=({th[0]:.4f},{th[1]:.4f}) sig_min={sv.min():.3e} |K-K*|/|K|={herm:.1e} sum_eig w={w.sum():.6e} trK^2={np.trace(K@K).real:.6e}'
        print(line)
        for name, sites in boxes.items():
            p = boxproj(L, sites); P = np.diag(p)
            X = 0.5*(P @ (I - D) + (I - D) @ P)
            A = Di @ X
            first = np.trace(A)                       # d/dm log det D_{mP} at 0
            c2 = -np.trace(A @ A).real                 # d^2/dm^2 log|det D_{mP}| at 0
            PK = P @ K
            trPK2 = np.trace(PK @ K).real; trPKPK = np.trace(PK @ PK).real
            Dp = np.linalg.inv(D.conj().T @ D)
            gB = np.trace(P @ Dp).real
            out = []
            for m in (1e-3, 0.1, 0.3, 1.0):
                DM = D + m*X
                sgn, ld = np.linalg.slogdet(DM)
                ev = np.linalg.eigvals(DM)
                # pairing lambda <-> conj(lambda): distance of spectrum to its conjugate
                pair = np.max(np.min(np.abs(np.conj(ev)[:, None] - ev[None, :]), axis=1))
                out.append(f'm={m:g}: arg det/pi={np.angle(sgn)/np.pi:+.2e} dlog|det|={ld-ld0[1]:+.4e} pair={pair:.1e}')
            kap, VK = np.linalg.eigh(0.5*(K + K.conj().T)); Pab = np.abs(VK.conj().T @ P @ VK)**2
            ka, kb = kap[:, None], kap[None, :]
            h = 0.5*ka*kb + 0.25*(ka**2*(1+ka*kb)/(1+ka**2) + kb**2*(1+ka*kb)/(1+kb**2))
            c2h = np.sum(Pab*h)
            fd = (np.linalg.slogdet(D + 1e-3*X)[1] + np.linalg.slogdet(D - 1e-3*X)[1] - 2*ld0[1])/1e-6
            print(f'    {name:5s} |B|={len(sites)} Re tr(D^-1X)={first.real:+.2e} Im={first.imag:+.3e} c2={c2:+.6e} (fd {fd:+.6e}, h-formula {c2h:+.6e}) '
                  f'trPK^2={trPK2:.6e} trPKPK={trPKPK:.6e} tr P(D*D)^-1={gB:.6e}')
            print('          ' + ' | '.join(out))
        # random nonnegative site masses on all sites: sign/phase of det and pairing
        for r in range(3):
            mm = np.repeat(rng.uniform(0, 1, L*L), 6); Mr = np.diag(mm)
            DM = D + 0.5*(Mr @ (I - D) + (I - D) @ Mr)
            sgn, ld = np.linalg.slogdet(DM); ev = np.linalg.eigvals(DM)
            pair = np.max(np.min(np.abs(np.conj(ev)[:, None] - ev[None, :]), axis=1))
            print(f'    random M>=0 #{r}: arg det/pi={np.angle(sgn)/np.pi:+.2e} pair={pair:.1e} dlog|det|={ld-ld0[1]:+.4e}')
    print(f'[t={time.time()-t0:.1f}s]')

def mom(files):
    for f in files:
        A = np.load(f)
        lp = A[:, 3]; w = np.exp(lp - lp.max()); w /= w.sum(); ess = 1/np.sum(w**2)
        print(f'[mom] {f.split("/")[-1]} nsamp={len(A)} ESS={ess:.0f}')
        for li, col in ((0, 7), (1, 16)):
            G = A[:, col]
            ms = [np.sum(w*G**s) for s in (1, 2, 3, 4, 5)]
            mq = [np.mean(G**s) for s in (1, 2, 3, 4, 5)]
            # weighted tail P(G>x) and local exponents
            xs = np.quantile(G, [0.5, 0.9, 0.99, 0.999])
            tl = [np.sum(w[G > x]) for x in xs]
            print(f'  link {li}: E0 G^s (s=1..5) = ' + ' '.join(f'{m:.4g}' for m in ms) +
                  ' | quenched ' + ' '.join(f'{m:.4g}' for m in mq))
            print(f'          x={np.round(xs,3)}  mu0 P(G>x)={np.array(tl)}  max G={G.max():.3f}  w-mass of top-10 G={np.sum(w[np.argsort(-G)[:10]]):.3e}')
            # weighted Hill estimator on top k (mu0): alpha = sum w / sum w log(G/G_k)
            o = np.argsort(-G)
            for k in (20, 50, 200):
                if k < len(G):
                    gk = G[o[k]]; ww = w[o[:k]]; a = ww.sum()/np.sum(ww*np.log(G[o[:k]]/gk))
                    aq = k/np.sum(np.log(G[o[:k]]/gk))
                    print(f'          Hill k={k}: mu0 {a:.3f}  quenched {aq:.3f}')

if __name__ == '__main__':
    if sys.argv[1] == 'mass':
        mass(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]))
    else:
        mom(sys.argv[2:])
