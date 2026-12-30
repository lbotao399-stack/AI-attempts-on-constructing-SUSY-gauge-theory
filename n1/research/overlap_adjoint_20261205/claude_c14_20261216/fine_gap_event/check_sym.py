# symmetric-reduction check (theta_s = 0): sym vs full grid at N=8; Hermiticity of single-mode forms.
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from stats import quartet_stats, cubic_group, grids_full
from oneloop import G_block, pstar_plus
t0 = time.time()
grp = cubic_group()
for N, th0 in ((8, 0.6), (8, 1.3)):
    L = (N, N, N, N); th = (th0, 0, 0, 0)
    rf = quartet_stats(L, th, sym=False); rs = quartet_stats(L, th, sym=True, group=grp)
    for key in ("Edelta_1", "Edelta_0", "Vdelta", "cov0", "trEW0sq", "Ekk"):
        print("N=%d th0=%.2f %-8s full=% .10e  sym=% .10e" % (N, th0, key, rf[key], rs[key]))
    print("   EW (Feynman) full vs sym max diff %.1e ; min|r*-r_m| %.3e" % (np.abs(rf["EW_1"] - rs["EW_1"]).max(), rf["minden"]))
# Hermiticity of single-mode forms
L = np.array([6, 6, 6, 6]); th = np.array([0.7, 0.2, 0.1, 0.3]); ps = pstar_plus(th, L)
KA, scA, KB = grids_full(L, th)
G1, _ = G_block(ps, ps, KA[:200]); G2, _ = G_block(ps, ps, -KA[:200]); P = G1 + np.swapaxes(G2, 1, 2)
hA = np.abs(P - np.conj(np.swapaxes(np.swapaxes(P, 1, 2), 3, 4))).max()
GB, _ = G_block(ps, ps, KB[:200]); hB = np.abs(GB - np.conj(np.swapaxes(np.swapaxes(GB, 1, 2), 3, 4))).max()
print("Hermiticity P_{nu mu}^+ = P_{mu nu}: A3 pairs %.1e (|P| %.1e), B %.1e" % (hA, np.abs(P).max(), hB))
print("[time %.1fs]" % (time.time() - t0))
