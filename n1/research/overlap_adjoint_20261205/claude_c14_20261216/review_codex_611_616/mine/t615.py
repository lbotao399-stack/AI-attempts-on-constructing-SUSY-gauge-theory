"""Independent check of #615 (block-alias selection), #616 (origin average),
and of the comparator hypothesis (base-point Polyakov vs averaged holonomy)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import numpy as np
from lib import Lat, perturb, mark, translate, su2

ext = (4, 4, 2, 2)
lat = Lat(ext)
c, x = 2, 0.4
theta = np.array([1.05, 0.35, 0.2, 0.15])
H = lat.flat(theta)
F = lambda U: mark(lat, U, c, x)
rng = np.random.default_rng(11)

# 1. block-translation covariance of the transported-source mark (random non-flat field)
Ur = perturb(H, {k: rng.normal(size=3) * 0.3 for k in H}, 1.0)
F0 = F(Ur)
for mu in (0, 1):
    e = [0, 0, 0, 0]; e[mu] = c
    e1 = [0, 0, 0, 0]; e1[mu] = 1
    print("mu=%d  F(T_c U)-F(U)=%.2e   F(T_1 U)-F(U)=%.2e" % (mu, F(translate(lat, Ur, e)) - F0, F(translate(lat, Ur, e1)) - F0))

def mode(mu, comp, p1, phase=0.3):
    B = {}
    for s in lat.sites:
        for nu in range(4):
            v = np.zeros(3)
            if nu == mu:
                v[comp] = 0.25 * np.cos(p1 * s[1] + phase)
            B[(s, nu)] = v
    return B

def dF(B, eps=1e-3, func=F, base=H):
    return (func(perturb(base, B, eps)) - func(perturb(base, B, -eps))) / (2 * eps)

def polyakov_angle(U, xs):
    P = np.eye(2, dtype=complex)
    for t in range(ext[0]):
        P = P @ U[((t,) + xs, 0)]
    return np.arccos(np.clip(np.real(np.trace(P)) / 2, -1, 1))

def avg_angle(U):
    vals = []
    for xs in itertools.product(*[range(e) for e in ext[1:]]):
        P = np.eye(2, dtype=complex)
        for t in range(ext[0]):
            P = P @ U[((t,) + xs, 0)]
        vals.append(np.real(np.trace(P)) / 2)
    return np.arccos(np.mean(vals))

modes = {
    "neutral A0, p1=pi/2 (non-alias)": mode(0, 2, np.pi / 2),
    "neutral A0, p1=pi   (alias)": mode(0, 2, np.pi),
    "neutral A2, p1=pi/2 (non-alias)": mode(2, 2, np.pi / 2),
    "neutral A2, p1=pi   (alias)": mode(2, 2, np.pi),
    "charged A0 sigma1, p1=pi (alias)": mode(0, 0, np.pi),
}
res = {}
for name, B in modes.items():
    d1, d2 = dF(B, 2e-3), dF(B, 1e-3)
    res[name] = d2
    print("DF[%s] = %.3e (eps=2e-3: %.3e)" % (name, d2, d1))

# 2. theta_0 derivative of the flat mark
h = 1e-4
th_p = theta.copy(); th_p[0] += h
th_m = theta.copy(); th_m[0] -= h
dFdth = (F(lat.flat(th_p)) - F(lat.flat(th_m))) / (2 * h)
print("dF_flat/dtheta_0 = %.6e" % dFdth)

# 3. comparator differentials on the non-alias temporal mode
B = modes["neutral A0, p1=pi/2 (non-alias)"]
eps = 1e-4
dthP = (polyakov_angle(perturb(H, B, eps), (0, 0, 0)) - polyakov_angle(perturb(H, B, -eps), (0, 0, 0))) / (2 * eps)
dthbar = (avg_angle(perturb(H, B, eps)) - avg_angle(perturb(H, B, -eps))) / (2 * eps)
print("theta_P(H)=%.6f  avg(H)=%.6f" % (polyakov_angle(H, (0, 0, 0)), avg_angle(H)))
print("D theta_P[B] = %.6e   D theta_bar[B] = %.3e" % (dthP, dthbar))
print("Dz[B] with base-point comparator = DF[B] - dF/dth0 * Dth_P = %.6e" % (res["neutral A0, p1=pi/2 (non-alias)"] - dFdth * dthP))
print("Dz[B] with averaged comparator   = %.3e" % (res["neutral A0, p1=pi/2 (non-alias)"] - dFdth * dthbar))

# 4. origin average (#616): Dm_bar[B] = mean_s DF[T_{-s} B]; alias mode
B = modes["neutral A0, p1=pi   (alias)"]
vals = []
for s in itertools.product(range(c), repeat=4):
    Bs = translate(lat, B, tuple(-si for si in s))
    vals.append(dF(Bs, 1e-3))
vals = np.array(vals)
print("alias mode: DF[T_-s B] over 16 origins: min %.4e max %.4e mean %.3e" % (vals.min(), vals.max(), vals.mean()))
