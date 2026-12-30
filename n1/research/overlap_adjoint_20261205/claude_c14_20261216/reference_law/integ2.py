# Temporal-angle marginal of the corrected reference law nu_{lambda,N} on the fundamental cube [0,pi/2]^4.
#   m_G(th0)  = int d^3 th_s  j (B - chi)          j = (sum_mu a_mu)^-2 = 64 lambda^3 J_Gauss,  a_mu = N^2 sin^2(th_mu/N)
#               + corner: (1/(4 pi^4)) int d^12 Z e^{-2 e_2(Z)} chi(|Z|) delta(th0 - lambda^{-1/4}|Z e_0|)    (exact quartic)
#   m_lo(th0) = int d^3 th_s 64 lambda^3 J_low B ,  m_up(th0) = int d^3 th_s 64 lambda^3 J_up B   (rigorous star bounds)
#   B = exp(-2 H_P) [top law]  or  exp(-2 H_P + 2[log lam* + H_A]_0^th) [massless gluino]
import numpy as np, sys, time
from numpy.polynomial.legendre import leggauss
from scipy import special
from lib import interp_matrix

PHIMAX, SPHI = 0.6423747198, 2.255917
def phi(s):
    x = np.sqrt(s); return x*special.dawsn(x)
def phistar(s0):
    return np.where(s0 <= SPHI, PHIMAX, phi(np.maximum(s0, SPHI)))
def chi_Z(R, R1=4.0, R2=8.0):
    x = np.clip((R2 - R)/(R2 - R1), 0, 1)
    with np.errstate(divide='ignore', over='ignore'):
        a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0); b = np.where(x < 1, np.exp(-1/np.maximum(1 - x, 1e-300)), 0.0)
    return a/(a + b)

def panels(edges, n):
    x0, w0 = leggauss(n); X = []; W = []
    for a, b in zip(edges[:-1], edges[1:]):
        X.append((a + b)/2 + (b - a)/2*x0); W.append((b - a)/2*w0)
    return np.concatenate(X), np.concatenate(W)

def th0_nodes(extra, n=8, step=0.05):
    e = [0, 1e-3, 3e-3, 0.01, 0.02, 0.04, 0.07, 0.1, 0.15, 0.2]
    e += list(np.arange(0.25, np.pi/2, step)) + [np.pi/2] + list(extra)
    e = np.array(sorted(set([round(v, 12) for v in e if 0 <= v <= np.pi/2])))
    return panels(e, n)

def ths_nodes(n=6):
    e = [0, 1e-3, 3e-3, 0.01, 0.02, 0.04, 0.07, 0.12, 0.2, 0.3, 0.45, 0.65, 0.9, 1.2, np.pi/2]
    return panels(e, n)

def marginals(N, variant, lam, lam_min, extra, n0=8, ns=6, rig=True):
    d = np.load("H_N%d.npz" % N); xn, HP, HA = d["xn"], d["HP"], d["HA"]
    t0, w0 = th0_nodes(extra, n0); ts, ws = ths_nodes(ns)
    Ms = interp_matrix(xn, ts); M0 = interp_matrix(xn, t0)
    as_ = N**2*np.sin(ts/N)**2
    A1 = as_[:, None, None]; A2 = as_[None, :, None]; A3 = as_[None, None, :]
    Ssp = A1 + A2 + A3
    W3 = ws[:, None, None]*ws[None, :, None]*ws[None, None, :]
    rs2 = ts[:, None, None]**2 + ts[None, :, None]**2 + ts[None, None, :]**2
    if variant == "massless":
        HA0 = np.einsum('a,b,c,d,abcd->', *[interp_matrix(xn, np.zeros(1))[0]]*4, HA)
        l0 = 4*np.sin(np.pi/(2*N))**2
        lsp = 4*np.sin(ts/N)**2; Lsp = lsp[:, None, None] + lsp[None, :, None] + lsp[None, None, :]
    mG = np.zeros(len(t0)); mlo = np.zeros(len(t0)); mup = np.zeros(len(t0)); mups = np.zeros(len(t0))
    for i, th in enumerate(t0):
        T = np.tensordot(M0[i], HP, axes=(0, 0))
        T = np.einsum('ia,jb,kc,abc->ijk', Ms, Ms, Ms, T, optimize=True)
        lB = -2*T
        if variant == "massless":
            U = np.tensordot(M0[i], HA, axes=(0, 0))
            U = np.einsum('ia,jb,kc,abc->ijk', Ms, Ms, Ms, U, optimize=True)
            lst = 4*np.sin((th - np.pi/2)/N)**2 + Lsp
            lB += 2*(np.log(lst) - np.log(l0) + U - HA0)
        B = np.exp(lB)
        a0 = N**2*np.sin(th/N)**2
        S = a0 + Ssp
        j = 1/S**2
        chi = chi_Z(np.sqrt(th**2 + rs2)*lam**0.25)
        mG[i] = (W3*j*(B - chi)).sum()
        if rig:
            a = [np.broadcast_to(a0, S.shape), np.broadcast_to(A1, S.shape), np.broadcast_to(A2, S.shape), np.broadcast_to(A3, S.shape)]
            ar = np.maximum(np.maximum(a[0], a[1]), np.maximum(a[2], a[3]))
            # star at r = argmax; product over the other three: replace the max by ar once
            # J_low: prod_{mu != r} (1-exp(-4 lam_min a_mu A_mu))/(4 A_mu), A_mu = ar + 2 (S - ar - a_mu)
            # J_up : prod_{mu != r} phi(2 lam a_r a_mu)/(2 a_r) ;  J_up*: phistar(2 lam_min a_r a_mu)/(2 a_r)
            lo = ar.copy(); up = ar.copy(); ups = ar.copy()
            used = np.zeros(S.shape, bool)
            for mu in range(4):
                isr = (a[mu] == ar) & (~used)
                used |= isr
                Am = ar + 2*(S - ar - a[mu])
                with np.errstate(divide='ignore', invalid='ignore'):
                    flo = np.where(isr, 1.0, -np.expm1(-4*lam_min*a[mu]*Am)/(4*Am))
                fup = np.where(isr, 1.0, phi(2*lam*ar*a[mu])/(2*ar))
                fups = np.where(isr, 1.0, phistar(2*lam_min*ar*a[mu])/(2*ar))
                lo *= flo; up *= fup; ups *= fups
            mlo[i] = 64*(W3*lo*B).sum(); mup[i] = 64*(W3*up*B).sum(); mups[i] = 64*(W3*ups*B).sum()
    return t0, w0, mG, mlo, mup, mups

if __name__ == "__main__":
    kw2 = 236193.3192
    h, H = np.pi/3, np.pi/2
    for (n0, ns) in ((8, 6), (10, 8)):
        t = time.time()
        t0, w0, mG, mlo, mup, mups = marginals(96, "top", kw2, 57597.0, [(np.pi-H)/2, (np.pi-h)/2], n0, ns)
        crn = np.load("corner.npz"); zc = (crn["edges"][1:] + crn["edges"][:-1])/2
        f = np.clip((np.abs(np.pi - 2*t0) - h)/(H - h), 0, 1)
        fc = np.clip((np.abs(np.pi - 2*kw2**-0.25*zc) - h)/(H - h), 0, 1)
        Z = (w0*mG).sum() + crn["hist"].sum()/(4*np.pi**4)
        Ef = ((w0*mG*f).sum() + (crn["hist"]*fc).sum()/(4*np.pi**4))/Z
        X = (w0*mlo*f).sum(); Y = (w0*mups*(1 - f)).sum()
        print("n0=%d ns=%d  Z~=%.6f  E_G f=%.6f   rigorous: X=%.6f Y*=%.6f  p_rig=%.6f   (%.1fs)" % (n0, ns, Z, Ef, X, Y, X/(X+Y), time.time()-t))
        sys.stdout.flush()
