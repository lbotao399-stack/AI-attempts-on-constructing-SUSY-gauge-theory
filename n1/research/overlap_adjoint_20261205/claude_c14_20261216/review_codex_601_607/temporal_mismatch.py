import sys, numpy as np
sys.path.insert(0, sys.argv[1])
import flatlib as F
pairs = [(0.0, 0.001), (0.0, 0.01), (0.0, 0.03)] if len(sys.argv) > 2 else [(0.0, np.pi/16), (0.0, np.pi/8), (0.0, np.pi/4), (np.pi/8, np.pi/4)]
base = {}
for a, b in pairs:
    for t in (a, b):
        if t not in base: base[t] = np.sort(F.spectrum([t, 0, 0, 0]))
    print(f"theta0={a:.4f} vs {b:.4f}: Mirsky={4*np.sum((base[a]-base[b])**2):.4e}  sigma_min {base[a][0]:.6f} {base[b][0]:.6f}")
