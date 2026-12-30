"""Quaternionic tests of the local comparison, including singular and rough fields.

Sampled rotations and a small finite stencil exercise deterministic identities.
The finite stencil is a test of the estimates, not a replacement for a stage
of the interacting theory.
"""

from itertools import combinations, product
import numpy as np


AXES = np.eye(4, dtype=np.int64)
PAIRS = list(combinations(range(4), 2))
CUBE = list(product((-1, 0, 1), repeat=4))
ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(92813)
COUNT = {}


def test(x, key):
    if not np.all(x):
        raise ValueError(key)
    COUNT[key] = COUNT.get(key, 0) + int(np.size(x))


def length(x):
    return np.sqrt((x*x).sum(axis=-1))


def unit(x):
    return x / length(x)[..., None]


def mul(a, b):
    r, x, y, z = np.moveaxis(a, -1, 0)
    s, u, v, w = np.moveaxis(b, -1, 0)
    return np.stack((r*s - x*u - y*v - z*w, r*u + x*s + y*w - z*v,
                     r*v + y*s + z*u - x*w, r*w + z*s + x*v - y*u), axis=-1)


def inv(a):
    return a * np.array([1., -1., -1., -1.])


def act(u, a):
    return mul(mul(u, a), inv(u))


def skew(q):
    return q * np.array([0., 1., 1., 1.])


def expq(a):
    z = skew(a)
    r = length(z)
    return np.cos(r)[..., None] * ONE + np.sinc(r/np.pi)[..., None] * z


def move(a, z):
    return np.roll(a, tuple(-v for v in z), axis=(0, 1, 2, 3))


def face(u, i, j):
    a, b = u[..., i, :], u[..., j, :]
    return mul(mul(a, move(b, AXES[i])), inv(mul(b, move(a, AXES[j]))))


def faces(u):
    return np.stack([face(u, i, j) for i, j in PAIRS], axis=-2)


def shift_field(u, g):
    return np.stack([mul(mul(g, u[..., i, :]), inv(move(g, AXES[i])))
                     for i in range(4)], axis=-2)


def path(u, z, order=range(4)):
    offset = np.zeros(4, dtype=int)
    t = np.broadcast_to(ONE, u.shape[:-2] + (4,))
    for i in order:
        for _ in range(abs(z[i])):
            if z[i] < 0:
                offset -= AXES[i]
                t = mul(t, inv(move(u[..., i, :], offset)))
            else:
                t = mul(t, move(u[..., i, :], offset))
                offset += AXES[i]
    return t


def staple(u):
    f = skew(faces(u))
    adj = np.zeros_like(u)
    avg = np.zeros_like(f)
    for z in CUBE:
        t = path(u, z)
        avg += act(t[..., None, :], move(f, z))
        off = move(u, z)
        for i in range(4):
            q = mul(mul(t, off[..., i, :]), inv(move(t, AXES[i])))
            adj[..., i, :] += skew(mul(q, inv(u[..., i, :])))
    return mul(expq(adj / len(CUBE)), u), avg / len(CUBE)


def smooth_test():
    n = 5
    raw = RNG.normal(size=(n,)*4 + (4, 4))
    g = unit(RNG.normal(size=(n,)*4 + (4,)))
    errors = []
    for h in (0.02, 0.01, 0.005, 0.0025):
        u = expq(raw * h)
        v, avg = staple(u)
        curvature = faces(u)
        chord = length(curvature - ONE)
        test(abs(length(curvature)-1) < 1e-13, "unit faces")
        test(abs(length(skew(curvature))**2 - chord**2*(1-chord**2/4)) < 1e-13,
             "skew versus chord")
        test(abs(length(v)-1) < 1e-13, "unit staples")
        err = np.max(length(skew(faces(v))-avg))
        errors.append(float(err))
        if h == 0.01:
            trial, avg2 = staple(shift_field(u, g))
            test(length(trial-shift_field(v, g)) < 2e-13, "staple gauge covariance")
            test(length(avg2-act(g[..., None, :], avg)) < 2e-13, "average gauge covariance")
    r = np.array(errors[:-1])/np.array(errors[1:])
    test((r > 3.5) & (r < 4.5), "second order error")
    print("max skew errors", ", ".join(f"{e:.6g}" for e in errors))
    print("halving ratios", ", ".join(f"{e:.5f}" for e in r))


def center_test():
    n = 5
    u = np.broadcast_to(ONE, (n,)*4 + (4, 4)).copy()
    u[0, 1, 2, 3, 0] = -ONE
    z = faces(u)
    r = length(z - ONE)
    test(np.count_nonzero(r) == 6, "one link has six incident faces")
    test(length(skew(z)) == 0, "skew blind at the center")
    v, avg = staple(u)
    test(length(v-u) == 0, "center comparison stays defined")
    test(length(avg) == 0, "averaged skew blind")
    test((r > 1/120).sum() == 6, "raw admission fails")
    test((r**2/2).sum() == 12, "unclipped cost twelve")
    for t in (0.2, 0.05, 0.001):
        test(abs(t*r[r > t].sum()-12*t) < 1e-13, "linear strong cost")
    g = unit(RNG.normal(size=(n,)*4 + (4,)))
    ug = shift_field(u, g)
    vg, _ = staple(ug)
    test(length(vg-shift_field(v, g)) < 3e-13, "center gauge covariance")

def selector_test(n):
    # Simplified two-column, transported secondary row with the correct
    # zero-frequency identity. The removal and witness counts are real.
    t = 0.05
    u = expq(RNG.normal(size=(n,)*4 + (4, 4)) * 0.001)
    u[0, 1, 2, 3, 0] = -ONE
    u[5, 3, 3, 1, 2] = expq(np.array([0., 0.21, -0.04, 0.12]))
    if n > 7:
        u[6, 7, 8, 9, 1] = expq(np.array([0., 0.08, 0., 0.]))
    q = faces(u)
    f = skew(q)
    r = length(q-ONE)
    large = r > t
    weak = f * (~large)[..., None]
    w = float(r[large].sum())
    mask = np.ones_like(large)
    sites = np.indices((n,)*4).transpose(1, 2, 3, 4, 0)
    total = 0
    for idx in np.argwhere(large):
        dist = abs(sites-idx[:4])
        dist = np.minimum(dist, n-dist).max(axis=-1)
        lost = r[tuple(idx)] > t*np.exp(dist)
        mask[lost] = False
        total += 6*lost.sum()
        test(6*lost.sum() <= 6*(1+2*np.log(r[tuple(idx)]/t))**4,
             "true witness multiplicity")
    test(not mask[large].any(), "a retained face is always weak")
    test((~mask).sum() <= total and (~mask & ~large).any(), "omitted weak rows")
    if n == 7:
        test(not mask.any(), "full coverage on the small torus")
    else:
        test(mask.any(), "some rows survive")

    def secondary(a):
        return (a + act(u[..., 0:1, :], move(a, AXES[0]))) / 2

    direct = 0.25
    complete = secondary(f)
    selected = complete * mask[..., None]
    # The two error sources can have opposite signs.
    deleted = -secondary(weak) * (~mask)[..., None]
    retained_strong = secondary(f-weak) * mask[..., None]
    test(length(selected-secondary(weak)-deleted-retained_strong) < 1e-13,
         "exact selector split")
    test(length(deleted).sum() <= total*t, "failed-row cost")
    test(length(retained_strong).sum() <= w+1e-13, "strong column cost")
    if n > 7:
        test(length(retained_strong).sum() > 0, "kept rows can read strong inputs")
    test(length(deleted).sum() > 0, "dropping omission is invalid")
    secondary_cost = (1-direct)*length(selected)**2/2
    weak_cost = direct*length(weak)**2/2 + secondary_cost
    strong = 0.01*t*r*large
    h = np.where(large, strong, direct*r**2/2) + secondary_cost
    test(weak_cost+strong <= h+1e-13, "complete row bound")
    print(f"large {large.sum()} failed weak {(~mask & ~large).sum()} kept {mask.sum()}")


def qmatrix(q):
    a, b, c, d = np.moveaxis(q, -1, 0)
    return np.stack((a-1j*d, -c-1j*b, c-1j*b, a+1j*d), axis=-1).reshape(*q.shape[:-1], 2, 2)


def kernel(points, w, u):
    count = len(points)
    z = np.zeros((count, count, 4))
    n = u.shape[0]
    for i, x in enumerate(points):
        z[i, i] = ONE
        for j in range(i+1, count):
            y = points[j]
            # Compare polygons in a common lift, retaining links across seams.
            cur = x.copy()
            v = ONE
            for k, d in enumerate(y-x):
                for _ in range(abs(d)):
                    if d > 0:
                        v = mul(v, u[tuple(cur % n)+(k,)])
                        cur[k] += 1
                    elif d < 0:
                        cur[k] -= 1
                        v = mul(v, inv(u[tuple(cur % n)+(k,)]))
            z[i, j] = v
            z[j, i] = inv(v)
    t = qmatrix(z)
    k = (t * np.outer(w, w)[..., None, None]).transpose(0, 2, 1, 3)
    return t, k.reshape(count*2, count*2)


def projection_test():
    n = 5
    offsets = np.array(list(product((0, 1), repeat=4)))
    pts = offsets + np.array([-1, 1, 2, 4])
    g = unit(RNG.normal(size=(n,)*4 + (4,)))
    u = expq(RNG.normal(size=(n,)*4 + (4, 4)) * 0.0004)
    indexes = tuple((pts % n).T)
    gauges = qmatrix(g[indexes])
    block = np.einsum("ij,ikl->ikjl", np.eye(len(pts)), gauges).reshape(32, 32)
    jmat = np.kron(np.eye(len(pts)), np.array([[0., -1.], [1., 0.]]))
    previous = None
    for radius in (0.81, 0.9, 1., 1.1, 1.25):
        w = np.exp(-(length(offsets-0.3)**2) / radius**2)
        w /= np.linalg.norm(w)
        t, k = kernel(pts, w, u)
        _, gk = kernel(pts, w, shift_field(u, g))
        test(abs(k - k.T.conj()) < 1e-14, "Hermitian kernel")
        test(abs(k @ jmat - jmat @ k.conj()) < 1e-14, "quaternionic kernel")
        test(abs(gk - block @ k @ block.conj().T) < 1e-13, "one global frame change")
        test(abs(np.linalg.norm(k)**2-2) < 1e-13, "rank-two total square")
        defect = np.linalg.norm(k @ k - k)
        test(defect < 0.01, "projection gap hypothesis")
        triangles = t[:, None, :, :, :] @ t.transpose(1, 0, 2, 3)[None, :, :, :, :]
        err = np.linalg.norm(triangles-t[:, :, None], axis=(-2, -1))
        bound = np.einsum("ijk,i,j,k->", err**2, w**2, w**2, w**2)
        test(defect**2 <= bound+1e-14, "triangle estimate")
        val, vec = np.linalg.eigh(k)
        test(np.count_nonzero(val > 0.5) == 2, "one quaternionic line")
        test(abs(np.diff(val.reshape(-1, 2), axis=1)) < 1e-13, "double eigenvalues")
        p = vec[:, -2:] @ vec[:, -2:].T.conj()
        if previous is not None:
            test(np.linalg.norm(p-previous, 2) < 0.5, "polar identification in radius")
        previous = p


def main():
    smooth_test()
    center_test()
    selector_test(7)
    selector_test(11)
    projection_test()
    print(f"PASS {sum(COUNT.values())} scalar checks in {len(COUNT)} groups")


if __name__ == "__main__":
    main()
