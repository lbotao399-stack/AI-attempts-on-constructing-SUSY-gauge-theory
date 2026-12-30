# Frame-free lower bound for ||A_flat(th0,th1) - A_flat(th0,0)||_HS^2 at b = 3, 9, 27.
# Exact alias sums on modes with rho < r_S; analytic bound |u| <= 1 + pi/rho on all other modes,
# hence sigma >= t_S := (1 + x^2 (1+pi/r_S)^2)^(-1/2) there.  Partial Mirsky over the k smallest.
import numpy as np
def u_mode(kap, b):
    m = 2*np.pi*np.arange(b)/b
    k = [kap[mu] + m for mu in range(4)]
    with np.errstate(divide="ignore", invalid="ignore"):
        f = [np.where(np.abs(np.sin(kk/2)) < 1e-300, 1.0, (np.sin(b*kk/2)/(b*np.sin(kk/2)))**2) for kk in k]
    K0, K1, K2, K3 = np.meshgrid(*k, indexing='ij'); F = np.einsum('i,j,k,l->ijkl', *f)
    S = [np.sin(K0), np.sin(K1), np.sin(K2), np.sin(K3)]
    w = (1-np.cos(K0)) + (1-np.cos(K1)) + (1-np.cos(K2)) + (1-np.cos(K3)) - 1
    s2 = S[0]**2 + S[1]**2 + S[2]**2 + S[3]**2; R = np.sqrt(w*w + s2)
    g = np.where(w > 0, 1/(R+w), (R-w)/s2)
    return float(F.sum()), np.array([(F*g*S[mu]).sum() for mu in range(4)])
def low_list(N, b, th, rS):
    nc = N//b; x = 2/(b+1); out = []
    K0 = (2*np.arange(nc)+1)*np.pi/N; Ks = 2*np.pi*np.arange(nc)/N
    per = 2*np.pi/b
    for q in (-1, 0, 1):
        sh = [2*q*t/N for t in th]
        d = [np.abs((Kv + s + per/2) % per - per/2) for Kv, s in zip((K0, Ks, Ks, Ks), sh)]
        D0, D1, D2, D3 = np.meshgrid(*d, indexing='ij'); rho = np.sqrt(D0**2+D1**2+D2**2+D3**2)
        for idx in zip(*np.nonzero(rho < rS)):
            kap = [ (K0, Ks, Ks, Ks)[mu][idx[mu]] + sh[mu] for mu in range(4)]
            a, u = u_mode(kap, b)
            assert abs(a-1) < 1e-9
            out.append((1+x*x*(u@u))**-0.5)
    tS = (1 + x*x*(1+np.pi/rS)**2)**-0.5
    return np.sort(np.array(out)), tS
print("threshold (1/97)^2/16 = %.3e" % ((1/97)**2/16))
for b in (3, 9, 27):
    N = 32*b; rS = 2.5*2*np.pi/N
    for th0 in (0.0, np.pi/8):
        H, tS = low_list(N, b, (th0, 0, 0, 0), rS)
        for th1 in (0.1, 0.5, np.pi/2):
            U, _ = low_list(N, b, (th0, th1, 0, 0), rS)
            k = min((H < tS).sum(), (U < tS).sum())
            lb = 4*((U[:k]-H[:k])**2).sum()
            print("b=%2d N=%3d th0=%.4f th1=%.4f  t_S=%.4f k=%3d  sigma_min H=%.6f U=%.6f  partial-Mirsky^2 >= %.4e"
                  % (b, N, th0, th1, tS, k, H[0], U[0], lb))
