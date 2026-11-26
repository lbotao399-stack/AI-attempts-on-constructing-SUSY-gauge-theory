from itertools import product
import numpy as np
from wilson_gauge import initial, geometry, curvature, mul, inv, staple, sweep
from ward_sample import shifts, measure, hop, G5, BIVECTOR, GAMMA

rng = np.random.default_rng(85183)
n = 2
geo = geometry(n)
volume = n**4
m = -1 / 2592


def direct(u):
    walk, rot = shifts(u, geo)
    d = (4 + m) * np.eye(12 * volume) + hop(
        np.eye(12 * volume, dtype=complex).reshape(volume, 4, 3, -1), walk, rot
    ).reshape(12 * volume, -1)
    return d


cold = initial(n, rng, False)
f = measure(cold, geo, m)
free = 0.0
for p in product(range(n), repeat=4):
    k = 2 * np.pi * np.array(p) / n
    k[0] += np.pi / n
    free += 3 * np.log((m + sum(1 - np.cos(k))) ** 2 + sum(np.sin(k) ** 2))
assert abs(f["log_abs_pf"] - free) < 2e-11 and f["sign"] == 1
u = initial(n, rng, True)
st = staple(u, *geo[1:], np.array([0]), 1)[0]
up = u.copy()
up[0, 1] = cold[0, 1]
price = curvature(u, geo)[1]
assert abs(curvature(up, geo)[1] - price + (mul(up[0, 1], st) - mul(u[0, 1], st))[0]) < 1e-12
u = initial(n, rng, True)
sweep(u, geo, 4, rng)
d = direct(u)
z = measure(u, geo, m)
spec = np.linalg.eigvalsh(
    np.einsum("ab,xbik->xaik", G5, d.reshape(volume, 4, 3, -1)).reshape(d.shape)
)
assert abs(np.log(abs(spec)).sum() / 2 - z["log_abs_pf"]) < 2e-11
assert z["negative_even_inertia"] + 3 * volume == np.count_nonzero(spec < 0)
eps = np.array([[0.0, 1.0], [-1.0, 0.0]])
c = np.block([[np.zeros((2, 2)), eps], [eps, np.zeros((2, 2))]])
skew = np.einsum("ab,xbik->xaik", c, d.reshape(volume, 4, 3, -1)).reshape(d.shape)
assert np.max(abs(skew + skew.T)) < 1e-12
ci = np.linalg.inv(c)
D = np.linalg.inv(d)[:, :12].reshape(volume, 4, 3, 4, 3)
field = curvature(u, geo)[0]
chi = np.einsum("xpi,pab->xaib", field, BIVECTOR)
mix = np.einsum("xpi,pab->xaib", field[:, :3], GAMMA[1:])
src = np.einsum("xpi,pab->xaib", field[:, :3], BIVECTOR[:3])[0]
src_b = chi[0] - src
res = np.zeros((3, 3, 2))
for j, o in enumerate((src, src_b, chi[0])):
    for k, sink in enumerate((chi, mix, np.einsum("xaib,bd->xaid", chi, GAMMA[0]))):
        for x, co in enumerate(geo[0]):
            t = n // 3
            w = float(co[0] == t) if k == 0 else 0.5 * (int(co[0] == t + 1) - int(co[0] == t - 1))
            if not w:
                continue
            a = np.einsum("aib,bidj,de,cje->ac", sink[x], D[x], ci, o)
            res[j, k] += w * np.array([np.trace(c @ a).real, np.trace(c @ GAMMA[0] @ a).real])
assert np.max(abs(res - z["channels"])) < 3e-12
gt = rng.normal(size=(volume, 4))
gt /= np.linalg.norm(gt, axis=-1, keepdims=True)
ug = np.stack([mul(mul(gt, u[:, i]), inv(gt[geo[1][:, i]])) for i in range(4)], axis=1)
zg = measure(ug, geo, m)
assert (
    abs(zg["log_abs_pf"] - z["log_abs_pf"]) < 2e-11
    and np.max(abs(np.array(zg["channels"]) - z["channels"])) < 2e-11
)
print(
    "Thermal free Fourier product, staple action, full Wilson inertia, literal C and C gamma0 projections, local gauge invariance passed."
)
