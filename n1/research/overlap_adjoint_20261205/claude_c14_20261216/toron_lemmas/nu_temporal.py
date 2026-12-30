# nu(Delta(theta_0) < Delta_a), Delta_a = 2N arcsin(a/N): temporal-only superset of R_a^c (toron_lemmas.md sec.1),
# under the reference law nu (top, lam=2 kappa_w) from the saved marginals of reference_law (c14/nu), and the uniform law.
import sys, os
NU = "/private/tmp/claude-501/s/778581959142/scratchpad/c14/nu"
sys.path.insert(0, NU); os.chdir(NU)
import numpy as np
from nu_funcs import E_G
kw2 = 236193.3192
for N in (96, 2592):
    d = np.load("marg_N%d.npz" % N); key = "top_%.6e" % kw2
    chk, _ = E_G(d, key, kw2, lambda t: (np.abs(np.pi - 2*np.mod(t, np.pi)) < np.pi/3).astype(float))
    print("N=%d check nu(Delta<pi/3)=%.6f" % (N, chk))
    for a in (0.1, 0.25, 0.5, 0.75, 1.0, 1.2, 1.32, 1.4):
        Da = 2*N*np.arcsin(a/N)
        p, _ = E_G(d, key, kw2, lambda t: (np.abs(np.pi - 2*np.mod(t, np.pi)) < Da).astype(float))
        print("  a=%.2f Delta_a=%.6f nu(Delta<Delta_a)=%.6f  uniform Delta_a/pi=%.6f" % (a, Da, p, Da/np.pi))
