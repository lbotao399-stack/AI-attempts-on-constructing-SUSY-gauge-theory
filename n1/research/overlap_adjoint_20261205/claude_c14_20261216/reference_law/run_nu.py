# Production: marginals of nu_{lambda,N} for one N (argv[1]), both gluino variants; save npz, print summary.
import numpy as np, sys, time
from integ2 import marginals

N = int(sys.argv[1])
kw2 = 236193.3192; LMIN = 57597.0
h, H = np.pi/3, np.pi/2
lams = [kw2] if N != 96 else [LMIN, kw2, 1e7, 1e10]
out = {}
for variant in ("top", "massless"):
    for lam in (lams if variant == "top" else [kw2]):
        t = time.time()
        t0, w0, mG, mlo, mup, mups = marginals(N, variant, lam, LMIN, [(np.pi-H)/2, (np.pi-h)/2], 8, 6, rig=(lam == kw2))
        key = "%s_%.6e" % (variant, lam)
        out[key + "_t0"] = t0; out[key + "_w0"] = w0; out[key + "_mG"] = mG
        out[key + "_mlo"] = mlo; out[key + "_mup"] = mup; out[key + "_mups"] = mups
        print("N=%d %s lam=%.4e done (%.1fs)" % (N, variant, lam, time.time() - t)); sys.stdout.flush()
np.savez("marg_N%d.npz" % N, **out)
