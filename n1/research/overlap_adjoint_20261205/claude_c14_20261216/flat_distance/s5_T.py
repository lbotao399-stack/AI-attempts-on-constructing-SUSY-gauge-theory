# Base-point Polyakov comparator: failure probability and sigma->infinity law-free lower bound on T.  Claude Opus 5.5.
# sigma_min(A_flat(theta,0,0,0)) exact (s1_flat.smin_t); delta = phi(x_b) - phi_blk ~ N(0, s_N^2) (s1b_perimeter.out);
# f = f_{h,H}, h=pi/3, H=pi/2; threshold g_h/2.
import numpy as np, math
from s1_flat_lib import smin_t, gh
h, H = np.pi/3, np.pi/2
f = lambda th: np.clip((np.abs(np.pi - 2*np.mod(th, np.pi)) - h)/(H - h), 0, 1)
thr = gh(h)/2
sN = {96: 0.00919, 288: 0.01729, 864: 0.03030, 2592: 0.05261, 7776: 0.09119, 23328: 0.15797, 69984: 0.27364}
print("q_N = P_delta(|smin(t0+delta)-smin(t0)| > g_h/2), t0 = pi/8;  c used for smin = min(N/32, 27) (slope saturates, s1_flat.out)")
zs = np.linspace(-8, 8, 3201); gw = np.exp(-zs**2/2); gw /= gw.sum()
for N, s in sN.items():
    c = min(N//32, 27)
    s0 = smin_t(np.pi/8, c)
    vals = np.array([abs(smin_t(np.pi/8 + s*z, c) - s0) > thr for z in zs], float)
    print("  N=%-6d s_N=%.5f  q_N=%.4f   (linear-slope value 2Phi(-g_h/2/(slope s_N)) = %.4f)" % (
        N, s, (gw*vals).sum(), math.erfc(thr/((c+1)/(64*c))/s/math.sqrt(2))))
print("sigma_N -> infinity (theta_P uniform, independent of A):  T_inf >= inf_S (1/pi) int_0^pi f(t) 1{|smin(t)-S| > g_h/2} dt")
for c in (27, 81):
    ts = np.linspace(0, np.pi, 3601)[:-1] + np.pi/7200
    sm = np.array([smin_t(t, c) for t in ts]); fv = f(ts)
    Ss = np.linspace(sm.min() - thr, sm.max() + thr, 4001)
    vals = [(fv*(np.abs(sm - S) > thr)).mean() for S in Ss]
    print("  c=%d: (1/pi) int f = %.5f (7/12 = %.5f);  T_inf >= %.5f  (vs 1/4 >= p/4)" % (c, fv.mean(), 7/12, min(vals)))
