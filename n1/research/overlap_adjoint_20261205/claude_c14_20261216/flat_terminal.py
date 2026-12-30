# Flat-connection terminal quadratic for the adjoint overlap tree blocking.
# Constant abelian SU(2) links exp(i theta_mu sigma_3 / N); adjoint charge q in {-1,0,1}
# sees per-link phase 2 q theta_mu / N.  Free overlap (Wilson kernel, mass -1):
#   D^{-1}(k) = 1 - i gamma.s/(R+w),  s_mu = sin k_mu, w = sum(1-cos k) - 1, R = sqrt(w^2+|s|^2).
# Tree blocking of width b: B(k) = prod_mu b^{-1} sum_{y<b} e^{i k_mu y}.
# X(K) = sum_aliases |B|^2 D^{-1} = a - i gamma.u ;  a == 1 (checked);  x = alpha/(1+alpha) = 2/(b+1)
# A = (1 + i x gamma.u)/(1 + x^2 |u|^2),  sigma(A) = (1 + x^2|u|^2)^{-1/2} (4 spins).
import numpy as np

def dir_arrays(Kvals, b, shift):
    m = np.arange(b)
    k = Kvals[:, None] + 2*np.pi*m[None, :]/b + shift          # (nK, b)
    sh = np.sin(k/2)
    with np.errstate(divide='ignore', invalid='ignore'):
        f = np.where(np.abs(sh) < 1e-300, 1.0, (np.sin(b*k/2)/(b*sh))**2)
    return np.sin(k), 1-np.cos(k), f

def u_field(N, b, theta, q, Ksets=None):
    """returns a (nK0,nK1,nK2,nK3) and u (4,...) for charge q"""
    nc = N//b
    Ks = [ (2*np.arange(nc)+1)*np.pi/N ] + [ 2*np.pi*np.arange(nc)/N ]*3
    if Ksets is not None:
        Ks = [Ks[mu][Ksets[mu]] for mu in range(4)]
    D = [dir_arrays(Ks[mu], b, 2*q*theta[mu]/N) for mu in range(4)]
    shp = tuple(len(K) for K in Ks)
    a = np.zeros(shp); u = np.zeros((4,)+shp)
    s1, c1, f1 = D[1]; s2, c2, f2 = D[2]; s3, c3, f3 = D[3]
    # spatial block broadcast: (n1,b,n2,b,n3,b)
    S1 = s1[:, :, None, None, None, None]; C1 = c1[:, :, None, None, None, None]; F1 = f1[:, :, None, None, None, None]
    S2 = s2[None, None, :, :, None, None]; C2 = c2[None, None, :, :, None, None]; F2 = f2[None, None, :, :, None, None]
    S3 = s3[None, None, None, None, :, :]; C3 = c3[None, None, None, None, :, :]; F3 = f3[None, None, None, None, :, :]
    ssp = S1**2 + S2**2 + S3**2
    csp = C1 + C2 + C3
    fsp = F1*F2*F3
    s0, c0, f0 = D[0]
    for i in range(shp[0]):
        acc_a = 0.0; acc = [0.0]*4
        for m0 in range(b):
            w = csp + c0[i, m0] - 1.0
            s2tot = ssp + s0[i, m0]**2
            R = np.sqrt(w*w + s2tot)
            with np.errstate(divide='ignore', invalid='ignore'):
                g = np.where(w > 0, 1.0/(R + w), np.where(s2tot > 0, (R - w)/s2tot, 0.0))
            wt = fsp*f0[i, m0]
            acc_a = acc_a + wt
            acc[0] = acc[0] + wt*g*s0[i, m0]
            acc[1] = acc[1] + wt*g*S1
            acc[2] = acc[2] + wt*g*S2
            acc[3] = acc[3] + wt*g*S3
        a[i] = acc_a.sum(axis=(1, 3, 5))
        for mu in range(4):
            u[mu, i] = np.broadcast_to(acc[mu], acc_a.shape).sum(axis=(1, 3, 5))
    return a, u

def coeffs(u, x):
    n2 = (u**2).sum(axis=0)
    c0 = 1.0/(1.0 + x*x*n2)
    return c0, x*u*c0, np.sqrt(c0)          # c0, cvec, sigma

if __name__ == "__main__":
    pass
