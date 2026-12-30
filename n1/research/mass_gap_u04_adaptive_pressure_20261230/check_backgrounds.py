"""Reconstruct AP matrices, then test finite probability tables in log units.

This is a test of the finite identities. The input mixtures are atomic and
have no claim to be quadratures for the interacting measure.
"""
from collections import Counter
from hashlib import sha256
from math import ceil, log
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
src = root / "mass_gap_u04_positive_resolvent_20261230" / "check_original.py"
if sha256(src.read_bytes()).hexdigest() != "d8bf7443a1948f502774761d9fe5d0f53b0ea900530756816d3d0639c6ca6560":
    raise RuntimeError("unexpected regulator checker")
w = runpy.run_path(str(src))
np = w["np"]
stats = Counter()
worst = {}
stops = Counter()
L2 = log(2)


def eq(label, a, b):
    d = float(np.max(np.abs(a-b))/max(1., float(np.max(np.abs(b)))))
    if not d <= 1e-9:
        raise AssertionError((label, d))
    stats[label] += 1
    worst[label] = max(d, worst.get(label, 0.))


def le(label, a, b):
    if not np.all(a <= b + 1e-9*np.maximum(1., np.abs(b))):
        raise AssertionError((label, a, b))
    stats[label] += 1


def add(xs):
    return np.logaddexp.reduce(xs)


def log_pf(grid):
    return np.log(grid).sum(axis=-1)/4


def restricted(h, b):
    # The omitted factors have weight 1. Multiplying the shifted factors
    # gives all elementary coefficients after removing the base determinant.
    x = 4*log(b)-2*np.log(h)
    row = np.full((len(h), 17), -np.inf)
    row[:, 0] = 0.
    for a in x.T:
        row[:, 1:] = np.logaddexp(row[:, 1:], row[:, :-1]+a[:, None])
    return log_pf(h)+np.logaddexp.reduce(row, axis=1)/8


def on_grid(x, m, b, name):
    n = x.shape[1]
    h = x+(1-x)*(m*m)
    base = log_pf(h)
    val = restricted(h, b)
    J = max(0, ceil(log(n/16)/L2+4*log(b/m)/L2))
    remaining = set(range(len(x)))
    by_j = {}
    cache = {}
    for j in range(J+1):
        v = b*b*2.**(-j/2)
        r = v*v/(h*h+v*v)
        S = r.sum(axis=1)
        group = [l for l in sorted(remaining) if S[l] <= 16]
        if not group:
            continue
        # Two equally spaced physical squared masses. All slots, including units.
        q = h+v*(1-h)
        u = h+2*v*(1-h)
        z, y = log_pf(q), log_pf(u)
        p = np.log(h*h+v*v).sum(axis=1)/8
        eq("initial mass", log_pf(x+(1-x)*m**2), base)
        eq("physical first", q, x+(1-x)*(m*m+v*(1-m*m)))
        eq("physical second", u, x+(1-x)*(m*m+2*v*(1-m*m)))
        # The derivative count is checked independently of the subset recurrence.
        def full(logw):
            qlog = np.logaddexp(2*np.log(h), 2*log(v)+logw)
            return qlog.sum(axis=1)
        eq("full determinant", full(0), 8*p)
        eq("count derivative", S, w["d4"](full, .001))
        subset = np.array(group)
        le("lower adaptive", val[subset], (2*j*L2+p)[subset])
        le("upper adaptive", (2*j*L2+p)[subset], val[subset]+log(13))
        le("upper chord", (2*z-y)[subset], (p+S/8)[subset])
        le("lower chord", p[subset], (2*z-y+S/4)[subset])
        le("ordered", z, y)
        le("likelihood ceiling", y-z, n*L2)
        k = np.ceil(np.maximum(0., (y-z)/L2)).astype(int)
        le("bin lower", y, z+k*L2)
        le("bin upper", z+k*L2, y+L2)
        price = z+(2*j-k)*L2
        le("local to direct", val[subset], price[subset]+L2+4)
        le("local reverse", price[subset], val[subset]+log(13)+2)
        by_j[j] = {i: [l for l in group if k[l] == i] for i in set(k[group])}
        cache[j] = (v, z, y)
        remaining.difference_update(group)
        stops[name, j] += len(group)
        if not remaining:
            break
    if remaining:
        raise AssertionError(("search exhausted", sorted(remaining), J))
    eq("disjoint cover", sum(len(g) for d in by_j.values() for g in d.values()), len(x))
    for g in [np.zeros(len(x)), np.linspace(-42., 42., len(x)), -base, -val]:
        old = add(g+base)
        target = add(g+val)-old
        D, P, O, F = [], [], [], []
        residual = []
        for j, cells in by_j.items():
            v, z, y = cache[j]
            Z, Y = add(g+z), add(g+y)
            prefactor = 2*Z-Y-old
            for A in [0., 1e4, -300.]:
                first = Z-old-A*v*(1-m*m)
                second = Y-old-2*A*v*(1-m*m)
                eq("scalar cancellation", 2*first-second, prefactor)
            residual.extend([abs(Z-old), abs(Y-old)])
            for k, group in cells.items():
                X, B = add((g+z)[group]), add((g+y)[group])
                a, c = X-Z, B-Y
                direct = X-old+(2*j-k)*L2
                paired = 2*X-B-old+2*j*L2
                overlap = 2*a-c+2*j*L2
                le("local paired lower", direct, paired)
                le("local paired upper", paired, direct+L2)
                eq("row factorization", paired, overlap+prefactor)
                D.append(direct)
                P.append(paired)
                O.append(overlap)
                F.append(overlap+prefactor)
        d, p, r, f = map(add, [D, P, O, F])
        eq("factorization", p, f)
        le("direct", target, d+L2+4)
        le("direct reverse", d, target+log(13)+2)
        le("paired", target, p+L2+4)
        le("paired reverse", p, target+log(26)+2)
        le("probabilities", target, r+L2+4+3*max(residual))
        le("probabilities reverse", r, target+log(26)+2+3*max(residual))


def main():
    native = w["native"]()
    n = native.shape[1]
    # Separate auxiliary spectra exercise saturation at and above degree 16.
    stress = np.array([np.concatenate((np.zeros(k), np.ones(n-k)))
                       for k in [0, 4, 8, 12, 16, 20, 24, 64, n]])
    smooth = np.array([np.geomspace(10.**(-p), 1., n) for p in [3, 5, 9, 17, 25]])
    for grid, name in [(native, "AP"), (np.vstack((stress, smooth)), "synthetic")]:
        for m in [1e-12, 1e-5, .005, .1, .5, 1.]:
            for b in [.002, .018, .11, .25, .48, .7]:
                on_grid(grid, m, b, name)
    for name in ["AP", "synthetic"]:
        s = [j for (q, j) in stops if q == name]
        print(name, "stopping indices", len(s), "distinct, range", min(s), max(s))
    print("PASS", sum(stats.values()), "table checks plus",
          sum(w["w"]["stats"].values()), "native checks")
    print("Worst scaled table error", max(worst.values()))
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
