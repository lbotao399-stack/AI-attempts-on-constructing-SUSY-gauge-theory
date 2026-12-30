"""Numerical diagnostics for the actual AP matrices and a synthetic atomic law.

Reimport the pinned SU(2) link builder, never a saved set of eigenvalues.
The discrete weights test normalized algebra on the resulting backgrounds.
They are not a quadrature rule for the interacting product of Haar measures.
"""
from hashlib import sha256
from pathlib import Path
import runpy

source = Path(__file__).resolve().parents[1]/"mass_gap_u04_actual_ward_gram_20261230"/"check_overlap.py"
if sha256(source.read_bytes()).hexdigest() != "8bc56cac469b4d901134dc84851c769de84cac89963064f9e8ae56d4d94bab1c":
    raise RuntimeError("changed overlap or gauge checker")
w = runpy.run_path(str(source))
check, bound, np, adj, gram, C, I, build = (
    w[f] for f in ("check", "bound", "np", "adj", "gram", "C", "eye", "link")
)
N = len(C)
d4 = w["b"]["d4"]
logsum = np.logaddexp.reduce


def log_pressure(x, p, b):
    with np.errstate(divide="ignore"):
        return np.logaddexp(p*np.log(x), (2*p)*np.log(b)).sum(axis=-1)/(4*p)


def log_mass(x, s):
    with np.errstate(divide="ignore"):
        return np.log(x+(1-x)*s).sum(axis=-1)/4


def physical(x, m, t):
    # x is a table of massless squared singular values, with all repetitions.
    v, u, k = t*t/(1+t*t), m*m, 1+t*t
    h = x+(1-x)*u
    delta = (1-u)*v
    a = h+(1-x)*delta
    q = t*t/(h+t*t)
    P = q.sum(axis=-1)/4
    Y = (k*P-N*t*t/4)
    check("physical affine response", Y, delta*((1-x)/a).sum(axis=-1)/4)
    check("physical reweighting", log_mass(x, u+delta),
          log_pressure(h, 1, t)-N*np.log1p(t*t)/4)
    for d in range(len(x)):
        bound("slot response positive", 0., Y[d])
        bound("slot response ceiling", Y[d], N/4)
        check("log weight derivative", Y[d],
              d4(lambda z: log_mass(x[d], u+delta*(1+z)), .0008))
    for p in [1, 2, 3, 4, 7]:
        c = np.exp(-sum(1/j for j in range(1, p))/2)
        tilt = log_pressure(h, 1, t) - sum((q**j).sum(axis=-1)/j for j in range(1, p))/4
        left, right = log_pressure(h, p, c*t), log_pressure(h, p, t)
        for j in range(len(x)):
            bound("compensated lower", left[j], tilt[j])
            bound("compensated upper", tilt[j], right[j])
    up, low = np.sqrt(v), np.sqrt(v/(2*np.e))
    toll = N*v*v/(8*np.e**2)
    W = log_mass(x, u+delta)-Y
    left, right = log_pressure(h, 2, low), log_pressure(h, 2, up)
    for j in range(len(x)):
        bound("physical lower", left[j], toll+W[j])
        bound("physical upper", W[j], right[j])
    return v, delta, h, P, Y, W, left, toll, right


def normalized(x, m, t, log_base):
    v, delta, h, P, Y, W, left, toll, right = physical(x, m, t)
    u = m*m

    def weights(z):
        return log_base+log_mass(x, u+delta*(1+z))

    raw = weights(0)
    Z, old = logsum(raw), logsum(log_base+log_mass(x, u))
    mu = np.exp(raw-Z)
    mean = mu @ Y
    check("total derivative", mean, d4(lambda z: logsum(weights(z)), .0008))
    check("center shift", mean, (1+t*t)*(mu @ P)-N*t*t/4)
    balance = Z-old-mean
    deficit = logsum(raw-Z+mean-Y)
    check("split", balance+deficit, logsum(log_base+W)-old)
    bound("Jensen", 0., deficit)
    bound("two-sided forward", logsum(log_base+left)-old, toll+balance+deficit)
    bound("two-sided necessary", balance+deficit, logsum(log_base+right)-old)
    for A in [-390., 0., 500., 1e5]:
        # Check against a genuinely different derivative computation. The
        # coefficient cancels for either sign even at large magnitude.
        # Also check the original large slope before subtracting it from the
        # residual. Differencing the uncentered expression in binary64 needlessly
        # magnifies the constant offset by the reciprocal step size.
        check("unshifted slope", d4(lambda z: logsum(weights(z))-old-A*delta*(1+z), .0008),
              mean-A*delta)
        linear = np.longdouble(A)*np.longdouble(delta)
        error = np.longdouble(Z-old)-linear
        slope = d4(lambda z: (logsum(weights(float(z)))-Z)-linear*z, np.longdouble(".0008"))
        check("quadratic removal", error-slope, balance)

    idx = np.arange(len(x))
    for j, bins in enumerate([np.floor(P).astype(int), idx % 3, idx, idx*0]):
        terms, rem, charges = [], [], []
        for i in sorted(set(bins)):
            keep = (bins == i)
            p = mu[keep].sum()
            loss = (mu[keep] @ Y[keep])/p-mean
            check("exact conditional response", loss,
                  (1+t*t)*((mu[keep] @ P[keep])/p-mu @ P))
            # Freeze the original bin at the test mass throughout.
            def branch(z):
                a = weights(z)
                return logsum(a[keep])-logsum(a)
            check("frozen branch derivative", loss, d4(branch, .0008))
            terms.append(p*np.exp(-loss))
            charges.append(p*loss)
            R = np.expm1(-loss)+loss
            bound("nonnegative remainder", 0., R)
            bound("one-sided bound", R, .5*np.exp(max(0., -loss))*loss**2)
            # The nonnegative excess is allowed to be arbitrarily large.
            extra = max(0., loss-.2)
            r = max(abs(loss-extra), .2)
            bound("excess bound", R, .5*np.exp(r)*r*r+extra)
            rem.append(p*R)
        check("drift", sum(charges), 0.)
        check("centered tally", sum(terms), 1+sum(rem))
        bound("tally necessary", np.log(sum(terms)), deficit)
        if j == 0:
            bound("tally forward", deficit, np.log(sum(terms))+(1+t*t))
        if j == 2:
            check("resolved equality", np.log(sum(terms)), deficit)
    return balance, deficit


def native():
    levels = []
    for axis, angle, noise, nullity in [
        (0, 0., False, 0), (0, 0., True, 0), (0, .3, True, 0),
        (2, .5, False, 0), (0, np.pi/4-.05, True, 0), (2, np.pi/4-.003, False, 0),
        (1, np.pi/4, False, 8), (2, np.pi/4, False, 8)]:
        D = build(axis, angle, noise)
        check("GW", D+adj(D), 2*gram(D))
        raw = np.linalg.svd(C @ D, compute_uv=False)**2
        check("nullity", (raw < 1e-22).sum(), nullity)
        bound("cap", raw.max(), 1.)
        x = np.where(raw < 1e-22, 0., np.minimum(1., raw))
        levels.append(x)
        for m in [0., .012, .3, 1.]:
            A = C @ (m*I+(1-m)*D)
            H = gram(A)
            a = x+(1-x)*m*m
            check("true ordered levels", np.linalg.eigvalsh(H)[::-1], a)
            for t in [.01, .08, .3, 1.]:
                s = np.sqrt((m*m+t*t)/(1+t*t))
                B = C @ (s*I+(1-s)*D)
                check("positive solve", gram(B)*(1+t*t), H+t*t*I)
                R = np.linalg.solve(H+t*t*I, t*t*I)
                check("measured trace", R.trace(), (t*t/(a+t*t)).sum())
                check("trace square", (R @ R).trace(), ((t*t/(a+t*t))**2).sum())
                check("mass volume", np.linalg.slogdet(B)[1]/2, log_mass(x, s*s))
                check("contact unit cancellation", ((1+t*t)*R-t*t*I).trace().real/4,
                      ((s*s-m*m)*(1-x)/(x+(1-x)*s*s)).sum()/4)
    return np.array(levels)


if __name__ == "__main__":
    grid = native()
    results = []
    for m in [0., 1e-5, .03, .5, 1.]:
        for t in [.003, .015, .08, .3, 1., 2.]:
            for weights in [np.zeros(len(grid)), np.linspace(-10., 10., len(grid)),
                            -log_mass(grid, (m*m+t*t)/(1+t*t))]:
                results.append(normalized(grid, m, t, weights))
    print("PASS", sum(w["stats"].values()), "checks on", len(grid), "AP backgrounds")
    print("Rank deficiencies", (grid == 0).sum(axis=1).tolist())
    print("Scalar and log deficit range", np.min(results, axis=0), np.max(results, axis=0))
    print("Worst scaled error", max(w["worst"].values()))
    print(dict(sorted(w["stats"].items())))
