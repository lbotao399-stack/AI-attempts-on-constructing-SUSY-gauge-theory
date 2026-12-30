# nu(R_a^c), R_a = {theta : N sigma_min(D_flat(theta)) >= a}, under the reference law nu (reference_law.md sec. 3, top law,
# lam = 2 kappa_w) and its perimeter-smeared version nu^sharp (sec. 5).  Gaussian part j (B - chi) on the cell [0,pi/2]^4
# + exact corner (corner.npz, chi-weighted, theta_0 = lam^-1/4 zeta_0).  Z~ from reference_law/analyze_nu.out.
# usage: python3 nu_Ra.py N ball   (smeared law nu^sharp: nu_sharp.py)
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ndtr
from fa_common import v_of, tensor_eval, Nsig_flat, interp_matrix

N = int(sys.argv[1]); mode = sys.argv[2]; t0 = time.time()
kw2 = 236193.3192; lam = kw2
Ztil = {96: 6.845573, 288: 6.847433, 864: 6.847640, 2592: 6.847663}[N]
here = os.path.dirname(os.path.abspath(__file__))
d = np.load(os.path.join(here, "inputs", "H_N%d.npz" % N)); xn, HP = d["xn"], d["HP"]
crn = np.load(os.path.join(here, "inputs", "corner.npz")); zc = (crn["edges"][1:] + crn["edges"][:-1])/2; hist = crn["hist"]
def chi_Z(R, R1=4.0, R2=8.0):
    x = np.clip((R2 - R)/(R2 - R1), 0, 1)
    with np.errstate(divide='ignore', over='ignore'):
        a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0); b = np.where(x < 1, np.exp(-1/np.maximum(1 - x, 1e-300)), 0.0)
    return a/(a + b)
def dens(T):
    """j (B - chi) at points T (n,4) in the cell"""
    a = N**2*np.sin(T/N)**2
    B = np.exp(-2*tensor_eval(HP, xn, T, chunk=1500))
    return (B - chi_Z(np.sqrt((T*T).sum(1))*lam**0.25))/a.sum(1)**2
def gl(n, a, b):
    x, w = leggauss(n); return (a + b)/2 + (b - a)/2*x, (b - a)/2*w

if mode == 'ball':
    # --- sanity: nu(Delta < pi/3) = nu(theta_0 > pi/3), cf. reference_law.md table (0.120528 at N=96)
    x0, w0 = gl(16, np.pi/3, np.pi/2)
    e = [0, 1e-3, 3e-3, 0.01, 0.03, 0.1, 0.3, 0.7, np.pi/2]
    xs = np.concatenate([gl(10, e[i], e[i+1])[0] for i in range(len(e) - 1)]); ws = np.concatenate([gl(10, e[i], e[i+1])[1] for i in range(len(e) - 1)])
    def dens_grid(x0, xs):
        # j (B - chi) on the product grid x0 (n0) x xs^3 by sequential contraction of the Chebyshev tensor (no chi: used away from corner)
        M0 = interp_matrix(xn, x0); Ms = interp_matrix(xn, xs)
        out = np.empty((len(x0), len(xs), len(xs), len(xs)))
        as_ = N**2*np.sin(xs/N)**2; Ssp = as_[:, None, None] + as_[None, :, None] + as_[None, None, :]
        for i in range(len(x0)):
            Hs = np.einsum('ia,jb,kc,abc->ijk', Ms, Ms, Ms, np.tensordot(M0[i], HP, axes=(0, 0)), optimize=True)
            out[i] = np.exp(-2*Hs)/(N**2*np.sin(x0[i]/N)**2 + Ssp)**2
        return out
    Dg = dens_grid(x0, xs)
    print("N=%d  check nu(theta_0 > pi/3) = %.6f   (reference_law.md: 0.120528 @96, 0.120581 @2592)" % (N, np.einsum('a,b,c,d,abcd->', w0, ws, ws, ws, Dg)/Ztil))

    # --- nu(R_a^c): hyperspherical coordinates about the resonant corner psi = (pi/2 - th0, th1, th2, th3) = r omega
    def omega_grid(n):
        al, wa = gl(n, 0, np.pi/2); be, wb = gl(n, 0, np.pi/2); ga, wg = gl(n, 0, np.pi/2)
        A, Bt, Gm = np.meshgrid(al, be, ga, indexing='ij')
        Om = np.stack([np.cos(A), np.sin(A)*np.cos(Bt), np.sin(A)*np.sin(Bt)*np.cos(Gm), np.sin(A)*np.sin(Bt)*np.sin(Gm)], -1).reshape(-1, 4)
        Wo = (np.einsum('a,b,c->abc', wa, wb, wg)*np.sin(A)**2*np.sin(Bt)).ravel()
        return Om, Wo
    def theta_of(r, Om):
        psi = r[..., None]*Om
        th = psi.copy(); th[..., 0] = np.pi/2 - psi[..., 0]
        return th
    def Nsig_ray(r, Om):
        return N*np.sqrt(v_of(2*r[..., None]*Om/N))       # charged level: delta = 2 psi
    def r_a(a, Om):
        rmax = (np.pi/2)/Om.max(1)
        lo = np.zeros(len(Om)); hi = rmax.copy()
        full = Nsig_ray(hi, Om) < a
        for _ in range(60):
            mid = (lo + hi)/2; m = Nsig_ray(mid, Om) < a
            lo = np.where(m, mid, lo); hi = np.where(m, hi, mid)
        return np.where(full, rmax, (lo + hi)/2), full
    def mass_ball(a, nang, nr=16):
        Om, Wo = omega_grid(nang); ra, full = r_a(a, Om)
        xr, wr = leggauss(nr)
        tot = 0.0; minabs = np.inf
        for s in range(0, len(Om), 400):
            om = Om[s:s+400]; R = ra[s:s+400]
            r = (R[:, None]*(xr[None] + 1)/2); wrr = (R[:, None]/2)*wr[None]*r**3
            T = theta_of(r, om[:, None, :]).reshape(-1, 4)
            minabs = min(minabs, np.sqrt((T*T).sum(1)).min())
            tot += (Wo[s:s+400, None]*wrr*dens(T).reshape(r.shape)).sum()
        return tot, full.any(), minabs
    # corner part of R_a^c: upper bound via theta_s = 0 (spatial angles only raise N sigma): theta_0 > pi/2 - N arcsin(a/N)
    def corner_upper(a):
        th0 = lam**-0.25*zc
        return hist[N*np.sin((np.pi - 2*th0)/(2*N)) < a].sum()/(4*np.pi**4)

    print("   a     nu(R_a^c)[ang 12]  [ang 16]   corner<=   nu(R_a)>=   E_nu#=2nu(R_a^c)  min|theta| in R_a^c   (1+(64/a)^2)/nu(R_a)  (1+(64/a)^2)/(1-2nu(R_a^c))")
    res = []
    for a in (0.1, 0.25, 0.5, 0.75, 1.0, 1.2, 1.4, 1.5, 1.55):
        m16, f16, mn = mass_ball(a, 12); m20 = mass_ball(a, 16)[0] if a in (0.5, 1.0, 1.5) else np.nan
        cu = corner_upper(a)
        nc = (m16 + cu)/Ztil
        res.append((a, nc))
        print("  %.2f   %.8f       %.8f   %.2e   %.6f    %.6f          %.4f                %.1f            %.1f"
              % (a, m16/Ztil, m20/Ztil, cu/Ztil, 1 - nc, 2*nc, mn, (1 + (64/a)**2)/(1 - nc), (1 + (64/a)**2)/(1 - 2*nc)))
        sys.stdout.flush()


print("[time %.1fs]" % (time.time() - t0))
