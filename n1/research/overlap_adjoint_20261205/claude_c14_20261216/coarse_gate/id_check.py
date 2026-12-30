# Task 1: exact identities, dense (Claude Opus 5.5).  Usage: python3 id_check.py {u1_2d|su2_2d|u1_4d|topo}
import sys, time
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")  # spurious Accelerate FP flags
from lib import Lat, u1_field, su2adj_field, site_gauge_matrix, opn, smin, SO3
from scipy.linalg import expm

t0 = time.time()
case = sys.argv[1]
rng = np.random.default_rng({'u1_2d': 11, 'su2_2d': 12, 'u1_4d': 13, 'topo': 15}[case])
H = lambda Z: Z.conj().T
Im = lambda Z: (Z - H(Z))/(2j)
Re = lambda Z: (Z + H(Z))/2
inv = np.linalg.inv


def compose(lat, U, steps):
    """composite Q and blocked field for successive block widths `steps`; returns list of levels."""
    levels = [(lat, U, None)]
    Qc = np.eye(lat.dim); cur, Uc = lat, U
    for l in steps:
        Q, Ub, C = cur.blockQ(Uc, l)
        Qc = Q @ Qc; levels.append((C, Ub, Q)); cur, Uc = C, Ub
    return Qc, levels


def gate(D, Dbar, Q, c):
    n = D.shape[0]; I = np.eye(n); Ic = np.eye(Q.shape[0])
    al = 2.0/(c - 1) if c > 1 else 0; x = 2.0/(c + 1); s = x*c
    Di = inv(D); Y = Q @ Im(Di) @ H(Q)
    out = {}
    out['ReDinv-1'] = opn(Re(Di) - I)
    L = D + al*H(Q) @ Q
    A = (1 + al)*(Ic - al*Q @ inv(L) @ H(Q))
    out['A-(1+ixY)^-1'] = opn(A - inv(Ic + 1j*x*Y))
    Dfl = c*D @ inv(I + (c - 1)*D); Dfli = inv(Dfl)
    out['Dfl^-1-(1+iK/c)'] = opn(Dfli - (I + 1j*Im(Di)/c))
    Z = Dbar @ Q - Q @ Dfl
    Dbi = inv(Dbar); Kbo = Im(Dbi)
    Dhati = Q @ Dfli @ H(Q)
    out['Dhat^-1-(1+iY/c)'] = opn(Dhati - (Ic + 1j*Y/c))
    out['(I-a)'] = opn((Dhati - Dbi) - Dbi @ Z @ Dfli @ H(Q))
    Dci = Q @ Di @ H(Q)/c + (1 - 1.0/c)/2*Ic
    out['(I-b)'] = opn((Dci - Dbi) - (Dbi @ Z @ Dfli @ H(Q) - (1 - 1.0/c)/2*Ic))
    sc = (1 + 1.0/c)/2
    out['A-s_c D_c'] = opn(A - sc*inv(Dci))
    R = -1j*Dbi @ Z @ Dfli @ H(Q)
    out['R-R*'] = opn(R - H(R))
    out['Y/c-Kbo-R'] = opn(Y/c - Kbo - R)
    out['A^-1-(1+is(Kbo+R))'] = opn(inv(A) - (Ic + 1j*s*(Kbo + R)))
    Abar = inv(Ic + 1j*s*Kbo)
    out['Abar-g_sc(Dbar)'] = opn(Abar - sc*Dbar @ inv(Ic + (sc - 1)*Dbar))
    sA, sAb, sDb = smin(A), smin(Abar), smin(Dbar)
    vals = dict(c=c, x=x, s=s, normR=opn(R), normKbo=opn(Kbo), normY_over_c=opn(Y)/c, xnormY=x*opn(Y),
                sminA=sA, sminAbar=sAb, sminDbar=sDb, sminD=smin(D),
                bound1=(1/sA, 1/sAb + s*opn(R)), bound2=(1/sAb**2, 1 + s*s*(1/sDb**2 - 1), s/sDb),
                bound3=(x*opn(Y), s*(opn(Kbo) + opn(R))), normA_Abar=opn(A - Abar), normZ=opn(Z))
    return out, vals, dict(A=A, R=R, Y=Y, Kbo=Kbo)


def report(tag, out, vals):
    print('==', tag)
    for k, v in out.items():
        print('  %-22s %.2e' % (k, v))
    for k, v in vals.items():
        if isinstance(v, tuple):
            print('  %-14s ' % k + '  '.join('%.6f' % u for u in v))
        else:
            print('  %-14s %.6f' % (k, v))


def run_case(lat, U, steps, tag, gauge_test=False, telescope=False):
    c = int(np.prod(steps))
    D, _ = lat.overlap(U)
    Qc, levels = compose(lat, U, steps)
    C, Ub, _ = levels[-1]
    Dbar, gapbar = C.overlap(Ub)
    out, vals, ops = gate(D, Dbar, Qc, c)
    vals['gap|Hbar|'] = gapbar
    report(tag, out, vals)
    if telescope and len(steps) > 1:
        # one-step remainders R_j at each level, D_j = D(U^(j))
        Ds = [D] + [lv[0].overlap(lv[1])[0] for lv in levels[1:]]
        tot = np.zeros_like(ops['R']); Qacc = []
        Rj = []
        for j in range(1, len(levels)):
            l = steps[j-1]; Dj1, Dj = Ds[j-1], Ds[j]; Qj = levels[j][2]
            I = np.eye(Dj1.shape[0])
            Dfl = l*Dj1 @ inv(I + (l - 1)*Dj1)
            Zj = Dj @ Qj - Qj @ Dfl
            Rj.append(-1j*inv(Dj) @ Zj @ inv(Dfl) @ H(Qj))
        i = len(steps)
        for j in range(1, i + 1):
            P = np.eye(Rj[j-1].shape[0])
            for k in range(j + 1, i + 1):
                P = levels[k][2] @ P
            tot = tot + (np.prod(steps[j:]) ** -1.0)*P @ Rj[j-1] @ H(P)
        print('  telescope ||R - sum_j (c_j/c) Q R_j Q*|| = %.2e   ||R_j|| = %s' %
              (opn(ops['R'] - tot), ' '.join('%.6f' % opn(r) for r in Rj)))
    if gauge_test:
        if lat.nc == 1:
            g = np.exp(1j*rng.uniform(0, 2*np.pi, lat.V)).reshape(-1, 1, 1)
        else:
            g = np.array([expm(sum(rng.standard_normal()*2*SO3[b] for b in range(3))) for _ in range(lat.V)]).astype(complex)
        Ug = lat.gauge(U, g)
        Dg, _ = lat.overlap(Ug)
        Qg, lv = compose(lat, Ug, steps)
        Dbg, _ = lv[-1][0].overlap(lv[-1][1])
        _, _, opsg = gate(Dg, Dbg, Qg, c)
        C = lv[-1][0]; ell = c
        gc = np.array([g[lat.idx(ell*C.coords[S])] for S in range(C.V)])
        Gc = site_gauge_matrix(C, gc)
        print('  gauge covariance: ||A(U^g)-Gc A Gc*|| = %.2e  ||R(U^g)-Gc R Gc*|| = %.2e  ||Kbo(U^g)-Gc Kbo Gc*|| = %.2e' %
              (opn(opsg['A'] - Gc @ ops['A'] @ H(Gc)), opn(opsg['R'] - Gc @ ops['R'] @ H(Gc)),
               opn(opsg['Kbo'] - Gc @ ops['Kbo'] @ H(Gc))))
    return out, vals


if case == 'u1_2d':
    lat = Lat((18, 18), 1)
    for amp in (0.0, 0.1, 0.3):
        U = u1_field(lat, rng, amp, 3.0) if amp > 0 else [np.ones((lat.V, 1, 1), complex) for _ in range(2)]
        run_case(lat, U, [3], '2D U(1) N=18 amp=%.1f c=3 (M=6)' % amp, gauge_test=(amp == 0.3))
        run_case(lat, U, [3, 3], '2D U(1) N=18 amp=%.1f c=9 composite 3x3 (M=2)' % amp, gauge_test=(amp == 0.3), telescope=True)
        run_case(lat, U, [9], '2D U(1) N=18 amp=%.1f c=9 one-step tree (M=2)' % amp)
elif case == 'su2_2d':
    lat = Lat((18, 18), 3)
    for amp in (0.1, 0.2):
        U = su2adj_field(lat, rng, amp, 3.0)
        run_case(lat, U, [3], '2D SU(2) adjoint N=18 amp=%.1f c=3 (M=6)' % amp, gauge_test=True)
        run_case(lat, U, [3, 3], '2D SU(2) adjoint N=18 amp=%.1f c=9 composite (M=2)' % amp, gauge_test=True, telescope=True)
elif case == 'u1_4d':
    lat = Lat((4, 4, 4, 4), 1)
    U = [np.ones((lat.V, 1, 1), complex) for _ in range(4)]
    run_case(lat, U, [2], '4D free N=4 c=2 (M=2)')
    U = u1_field(lat, rng, 0.2, 1.0)
    run_case(lat, U, [2], '4D U(1) N=4 amp=0.2 c=2 (M=2)', gauge_test=True)
elif case == 'topo':
    lat = Lat((18, 18), 1)
    for q in (1, 2):
        U = u1_field(lat, rng, 0.05, 3.0, charge=q)
        D, gap = lat.overlap(U)
        G5 = lat.G5()
        for steps in ([3], [3, 3]):
            Qc, lv = compose(lat, U, steps)
            C, Ub, _ = lv[-1]
            Dbar, gapb = C.overlap(Ub)
            def kern(DD, LL):
                w, v = np.linalg.eig(DD)
                k = np.abs(w) < 1e-8
                if k.sum() == 0:
                    return 0, 0, np.abs(w).min()
                vk = v[:, k]; ch = np.real(np.diag(H(vk) @ LL.G5() @ vk)/np.diag(H(vk) @ vk))
                return int(k.sum()), int(np.round(ch.sum())), np.sort(np.abs(w))[int(k.sum())]
            kd = kern(D, lat); kb = kern(Dbar, C)
            QK = None
            w, v = np.linalg.eig(D); vk = v[:, np.abs(w) < 1e-8]
            qn = np.linalg.svd(Qc @ vk, compute_uv=False).min() if vk.shape[1] else 0
            print('topo charge=%d c=%d: fine dimker=%d sum chir=%d next|lam|=%.4f ; coarse dimker=%d sum chir=%d next|lam|=%.4f ; '
                  'sigma_min(Q|kerD)=%.4f gap|H|=%.3f gap|Hbar|=%.3f' % (q, int(np.prod(steps)), *kd, *kb, qn, gap, gapb))
print('[time %.1f s]' % (time.time() - t0))
