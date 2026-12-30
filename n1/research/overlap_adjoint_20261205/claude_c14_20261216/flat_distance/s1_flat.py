# S1: exact flat-connection quantities (Claude Opus 5.5).
#  (a) sigma_min(A_flat) vs temporal angle; tau_h = min over E_h (spatial shifts checked); compare g_h.
#  (b) temporal mismatch: frame-free lower bound |sigma_min(t0+d)-sigma_min(t0)| and common-frame op norm.
#  (c) perimeter split of the base-point Polyakov angle; threshold N*; sigma->infinity law-free lower bound on T.
import time, numpy as np
from common import u_block, u_block_t, sigma_of_u, Ablock_diff, Bsq
t00 = time.time()
LAM = 236193.3          # lambda = 2 kappa_w (reference_law.md section 1)

def smin_t(theta0, c):
    """sigma_min(A_flat(theta0,0,0,0)) over q in {0,+1,-1}, all K0, spatial K=0 (temporal aliases only)."""
    N = 32*c; x = 2.0/(c+1)
    K0 = (2*np.arange(32)+1)*np.pi/N
    best = 1.0
    for q in (0, 1, -1):
        for k in K0:
            s = sigma_of_u(u_block_t(np.array([k + 2*q*theta0/N, 0, 0, 0]), c), x)
            best = min(best, s)
    return best

def gh(h): return h/(h + 96*np.pi)

print("(a) sigma_min(A_flat(theta0,0,0,0)), spatial K=0; formula Delta(c+1)/(128c), Delta=|pi-2 theta0|")
for c in (3, 9, 27):
    row = []
    for t0 in (0.0, np.pi/8, np.pi/4, np.pi/3, 5*np.pi/12):
        s = smin_t(t0, c); D = abs(np.pi - 2*t0)
        row.append("t0=%.4f: %.6e (fml %.6e)" % (t0, s, D*(c+1)/(128*c)))
    print(" c=%d " % c + "; ".join(row))

print("spatial-shift check (full c^4 alias sum), q=+1, K0=-pi/N (mod 2pi/c), theta0=(pi-h)/2, h=pi/3; spatial kappa_j = 2 th_j/N:")
for c in (3, 9):
    N = 32*c; x = 2.0/(c+1); t0 = (np.pi - np.pi/3)/2
    k0 = 63*np.pi/N + 2*t0/N - 2*np.pi/c
    out = []
    for ths in ((0, 0, 0), (0.1, 0, 0), (0.5, 0, 0), (np.pi/2, 0, 0), (np.pi/2,)*3, (0.3, 0.7, 1.1)):
        # choose K_j minimizing |K_j + 2 th_j/N| on the grid 2 pi k/N -> kappa_j = 2 th_j/N itself (th_j<=pi/2)
        kap = np.array([k0] + [2*t/N for t in ths])
        out.append("%s: %.6e" % (str(tuple(round(t, 3) for t in ths)), sigma_of_u(u_block(kap, c), x)))
    print(" c=%d " % c + "; ".join(out))

print("tau_h(c) = sigma_min at theta0=(pi-h)/2 (spatial 0) vs g_h:")
for h in (np.pi/3, np.pi/2):
    print("  h=%.4f g_h=%.6e g_h/2=%.6e | " % (h, gh(h), gh(h)/2) +
          " ".join("c=%d tau=%.6e" % (c, smin_t((np.pi - h)/2, c)) for c in (3, 9, 27)))

print("\n(b) temporal mismatch d: frame-free LB  |smin(t0+d)-smin(t0)|  ; slope d smin/d t0 (central diff 1e-5)")
for c in (3, 9, 27):
    for t0 in (0.0, np.pi/8, np.pi/4):
        e = 1e-5
        sl = (smin_t(t0+e, c) - smin_t(t0-e, c))/(2*e) if t0 > 0 else (smin_t(e, c) - smin_t(0, c))/e
        vals = " ".join("d=%.2f:%.3e" % (d, abs(smin_t(t0+d, c) - smin_t(t0, c))) for d in (0.01, 0.05, 0.1, 0.2, 0.5))
        print("  c=%d t0=%.4f slope=%.5e | %s" % (c, t0, sl, vals))

def opdiff_common(c, t0, d, stride):
    """max over (q,K) blocks (K on a stride subgrid; low |K| always included) of ||A_K(t0)-A_K(t0+d)||, common frame"""
    N = 32*c; x = 2.0/(c+1)
    K0 = (2*np.arange(32)+1)*np.pi/N
    ks = sorted(set(list(range(0, 32, stride)) + [0, 1, 2, 31, 30]))
    Ks = 2*np.pi*np.array(ks)/N
    best = (0.0, None)
    for q in (1, -1):
        for a in K0:
            for b1 in Ks:
                for b2 in Ks:
                    for b3 in Ks:
                        k1 = np.array([a + 2*q*t0/N, b1, b2, b3]); k2 = k1.copy(); k2[0] += 2*q*d/N
                        v = Ablock_diff(u_block(k1, c), u_block(k2, c), x)
                        if v > best[0]: best = (v, (q, a*N/np.pi, b1*N/(2*np.pi), b2*N/(2*np.pi), b3*N/(2*np.pi)))
    return best

print("common-frame ||A_flat(t0,0,0,0)-A_flat(t0+d,0,0,0)||_op, max over blocks (c=3 stride 4 + low; K0 all):")
for t0 in (0.0, np.pi/8):
    for d in (0.01, 0.1):
        v, arg = opdiff_common(3, t0, d, 4)
        print("  c=3 t0=%.4f d=%.2f: %.6e at (q,K0 N/pi,k1,k2,k3)=%s" % (t0, d, v, str(arg)))
print("  time %.1f s" % (time.time() - t00))
