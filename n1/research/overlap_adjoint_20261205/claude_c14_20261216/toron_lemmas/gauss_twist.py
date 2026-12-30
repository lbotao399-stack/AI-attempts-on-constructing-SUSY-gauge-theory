# Gaussian charged-scalar model (one complex charged component, precision kappa_hat^2, lambda=1) on the N^4 torus,
# twisted momenta kappa = 2 pi n/N + 2 theta/N.  Two toron-shift maps by phi in direction 0:
#  seam : field unchanged, extra phase e^{2 i phi} on the N^3 temporal bonds x_0=N-1 -> 0  (== toron theta_0+phi after gauge map)
#  rigid: mode coefficients c_n fixed, theta_0 -> theta_0+phi (== uniform phase gradient)
# Exact: Delta S = Re[z Q], z=-2(e^{2i phi}-1), Q = sum_seam A conj(B); mean, sd (Wick); KL = E Delta S - sum log(kh2(th+phi)/kh2(th)).
# rigid: logRN = const - sum r_n X_n, X_n~Exp(1): sd = (sum r^2)^{1/2}, KL = sum (r - log(1+r)).
import numpy as np, sys
def kh2(k): return 4*np.sin(k/2)**2
def run(N, th, phi):
    k1 = 2*np.pi*np.arange(N)/N
    sp = (kh2(k1 + 2*th[1]/N)[:,None,None] + kh2(k1 + 2*th[2]/N)[None,:,None] + kh2(k1 + 2*th[3]/N)[None,None,:])
    acb = np.zeros((N,N,N), complex); aca = np.zeros((N,N,N)); slog = 0.0; r1 = 0.0; r2 = 0.0; kl_r = 0.0
    for n0 in range(N):
        kap0 = k1[n0] + 2*th[0]/N
        q = kh2(kap0) + sp; C = 1.0/q
        acb += np.exp(1j*kap0)*C/N; aca += C/N
        q2 = kh2(kap0 + 2*phi/N) + sp
        slog += np.log(q2/q).sum()
        r = q2/q - 1; r1 += r.sum(); r2 += (r*r).sum(); kl_r += (r - np.log1p(r)).sum()
    z = -2*(np.exp(2j*phi) - 1)
    mean = np.real(z*acb.sum())
    var = 0.5*(np.real(z*z*(acb**2)).sum() + abs(z)**2*(aca*aca).sum())
    return mean, np.sqrt(var), mean - slog, slog, np.sqrt(r2), kl_r
def mc(N, th, phi, ns, seed=1):
    # brute-force check of mean/sd of Delta S by sampling the Gaussian field in position space
    rng = np.random.default_rng(seed)
    k1 = 2*np.pi*np.arange(N)/N
    K = np.meshgrid(*[k1 + 2*th[m]/N for m in range(4)], indexing='ij')
    q = sum(kh2(K[m]) for m in range(4))
    out = []
    for s in range(ns):
        c = (rng.standard_normal(q.shape) + 1j*rng.standard_normal(q.shape))/np.sqrt(2*q)
        # psi(x) = V^{-1/2} sum_n c_n e^{i k_n x}  (kappa phase carried by bonds)
        psi = np.fft.ifftn(c)*np.sqrt(N**4)
        A = np.exp(2j*th[0]/N)*psi[0]      # psi(x+0hat) at x_0=N-1 is psi at x_0=0 (periodic field, bond phase e^{i 2 th0/N})
        B = psi[N-1]
        dS = np.sum(np.abs(np.exp(2j*phi)*A - B)**2 - np.abs(A - B)**2)
        out.append(dS)
    out = np.array(out); return out.mean(), out.std(ddof=1), out.std(ddof=1)/np.sqrt(ns)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "mc":
        for th in [(np.pi/2-0.3,0,0,0), (np.pi/4,0.3,0.2,0.1)]:
            for phi in (0.1, 0.5):
                m, s, _, _, _, _ = run(6, th, phi); mm, ss, se = mc(6, th, phi, 4000)
                print("MC N=6 th=%s phi=%.1f: exact mean %.5f sd %.5f | MC mean %.5f +- %.5f sd %.5f" % (np.round(th,3), phi, m, s, mm, se, ss))
    else:
        for th in [(np.pi/2-0.3,0,0,0), (np.pi/4,0.3,0.2,0.1)]:
            for phi in (0.1, 0.5):
                for N in (8, 12, 16, 24, 32, 48):
                    m, s, kl, slog, sdr, klr = run(N, th, phi)
                    print("th=%s phi=%.1f N=%3d | seam: E dS=%.6e sd=%.6e KL=%.6e KL/(N^3 sin^2 phi)=%.6f sd/N^1.5=%.6f | log Zratio=%.5f | rigid: sd=%.6e sd/(N phi)=%.6f KL=%.6e KL/(N phi)^2=%.6f"
                          % (np.round(th,3), phi, N, m, s, kl, kl/(N**3*np.sin(phi)**2), s/N**1.5, slog, sdr, sdr/(N*phi), klr, klr/(N*phi)**2))
                    sys.stdout.flush()
