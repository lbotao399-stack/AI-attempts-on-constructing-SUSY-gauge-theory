# Shared functions of the temporal angle for the benchmark h=pi/3, H=pi/2 (#606 eq. (1),(7)).
import numpy as np
h, H = np.pi/3, np.pi/2
a0 = 2 - (H + h)/np.pi
crn = np.load("corner.npz"); zc = (crn["edges"][1:] + crn["edges"][:-1])/2; hist = crn["hist"]
def f_of(th):
    d = np.abs(np.mod(2*th, 2*np.pi) - np.pi)
    return np.clip((d - h)/(H - h), 0, 1)
def an(n):
    return 2*(np.cos(n*H) - np.cos(n*h))/(np.pi*(H - h)*n**2)
def G3(N):     # N^-3 sum_{k_s != 0} 1/sum 4 sin^2 ; exact for N=96 (consts.out), fit 0.252731 - 0.1128/N beyond
    return {96: 0.25037913}.get(N, 0.252731 - 0.1128/N)
def fsig(th, sig, nmax=4000):
    if sig == 0: return f_of(th)
    th = np.asarray(th, float); out = np.empty_like(th)
    n = np.arange(1, nmax + 1); c = an(n)*(-1.0)**n*np.exp(-2*n**2*sig**2)
    keep = np.abs(c) > 1e-17; n = n[keep]; c = c[keep]
    for s in range(0, len(th), 2000):
        out[s:s+2000] = a0/2 + np.einsum('n,nj->j', c, np.cos(2*np.outer(n, th[s:s+2000])))
    return out
def E_G(d, key, lam, g):
    t0, w0, mG = d[key + "_t0"], d[key + "_w0"], d[key + "_mG"]
    num = (w0*mG*g(t0)).sum() + (hist*g(lam**-0.25*zc)).sum()/(4*np.pi**4)
    Z = (w0*mG).sum() + hist.sum()/(4*np.pi**4)
    return num/Z, Z
