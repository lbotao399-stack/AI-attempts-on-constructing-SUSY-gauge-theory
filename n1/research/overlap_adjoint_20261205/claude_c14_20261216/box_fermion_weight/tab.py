# bootstrap of log||rho||_p from saved samples; Lemma H radial bounds R and Gaussian R_G
import numpy as np, glob
from math import lgamma, log
rng = np.random.default_rng(5)
def lr(lf, p):
    a = lf - lf.max(); return np.log(np.mean(np.exp(p * a))) / p - np.log(np.mean(np.exp(a)))
for f in sorted(glob.glob("lf_*.npy")):
    lf = np.load(f); bs2 = [lr(rng.choice(lf, lf.size), 2) for _ in range(400)]; bs4 = [lr(rng.choice(lf, lf.size), 4) for _ in range(400)]
    print(f"{f}: S={lf.size} log||rho||_2 = {lr(lf,2):.3f} (boot sd {np.std(bs2):.3f})  log||rho||_4 = {lr(lf,4):.3f} (boot sd {np.std(bs4):.3f})")
R = lambda q, d, p: (1 + 2 * q / d) * (1 + 2 * q * p / d) ** (-1 / p)
RG = lambda q, d, p: np.exp((lgamma(d / 2 + q * p) - lgamma(d / 2)) / p - (lgamma(d / 2 + q) - lgamma(d / 2)))
for d in (12, 96):
    for p in (2, 4):
        print(f"d={d} p={p}: " + "  ".join(f"q={q}: logR={log(R(q,d,p)):.3f} logR_G={log(RG(q,d,p)):.3f}" for q in (2, 4, 8, 16, 64, 256, 1024)))
