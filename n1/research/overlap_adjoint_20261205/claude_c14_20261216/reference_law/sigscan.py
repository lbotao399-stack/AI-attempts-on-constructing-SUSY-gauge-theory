# inf over sigma of rigorous lower bounds for E_{nu_sigma} f (top law, lambda = 2 kappa_w):
#   tree bound X_s/(X_s+Y_s) (saved star marginals) and the law-free Fourier bound a0/2 - sum_n |a_n| e^{-2 n^2 s^2}.
import numpy as np
from nu_funcs import fsig, an, a0
kw2 = 236193.3192
n = np.arange(1, 4001)
for N in (96, 2592):
    d = np.load("marg_N%d.npz" % N); key = "top_%.6e" % kw2
    t0, w0, mlo, mup = d[key + "_t0"], d[key + "_w0"], d[key + "_mlo"], d[key + "_mup"]
    best = []
    for s in np.round(np.arange(0.0, 1.501, 0.01), 2):
        g = fsig(t0, s); X = (w0*mlo*g).sum(); Y = (w0*mup*(1 - g)).sum()
        four = a0/2 - (np.abs(an(n))*np.exp(-2*n**2*s**2)).sum()
        best.append((s, X/(X + Y), four, max(X/(X + Y), four)))
    b = np.array(best)
    i = int(np.argmin(b[:, 3]))
    print("N=%d  min_sigma max(tree, Fourier) = %.4f at sigma=%.2f (tree %.4f, Fourier %.4f); sigma>=1.5: Fourier >= %.4f"
          % (N, b[i, 3], b[i, 0], b[i, 1], b[i, 2], b[-1, 2]))
