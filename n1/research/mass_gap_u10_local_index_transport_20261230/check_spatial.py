"""Independent finite checks of the two-profile calculation and low filters."""

from collections import Counter

import numpy as np

rng = np.random.default_rng(2973152)
counts = Counter()


def check(tag, result):
    if not np.all(result):
        raise AssertionError(tag)
    counts[tag] += np.size(result)


def close(tag, x, y):
    check(tag, np.isclose(x, y, atol=2.e-8, rtol=2.e-9))


def geometric():
    # One-dimensional estimate before averaging four directions.
    for n in range(1, 61):
        v = np.arange(1+n//2) / n
        for h in range(1, n+1):
            phases = 2*np.pi*np.outer(np.arange(1, h+1), v)
            cost = (1-np.cos(phases)).mean(axis=0)
            check("averaged test", cost + 2.e-14 >= 8/81*np.minimum(1, (h*v)**2))
    for n in [3, 5, 16, 33, 64, 97]:
        z = rng.integers(-n//2+1, n//2+1, (80, 4))
        for length in np.geomspace(1/n, 1, 31):
            h = int(1/length)
            cost = (1-np.cos((2*np.pi/n)*z[..., None]*np.arange(1, h+1))).mean((1, 2))
            check("four directions", cost + 2.e-14 >= np.minimum(
                1, np.sum(z**2, axis=1)/(n*length)**2)/648)


def permute(g):
    # The four half-size slots per site are ++--.
    return np.array([i for x in range(g) for i in
                     (2*x, 2*x+1, 2*g+2*x, 2*g+2*x+1)])


def matrix(g, sign, m, scale):
    # Use two identical real blocks. Return one of them.
    # Inactive slots have D=1. The rectangular active map has excess +/- 2 or 0.
    p = 2*g - 2*(sign < 0)
    n = 2*g - 2*(sign > 0)
    u, _ = np.linalg.qr(rng.normal(size=(2*g, p)))
    v, _ = np.linalg.qr(rng.normal(size=(2*g, n)))
    embed = np.block([[u, np.zeros((2*g, n))], [np.zeros((2*g, p)), v]])[permute(g)]
    normal = scale*rng.normal(size=(p, n))/np.sqrt(p+n)
    anti = np.block([[np.zeros((p, p)), normal], [-normal.T, np.zeros((n, n))]])
    unit = np.eye(n+p)
    rigid = np.eye(4*g)
    d = rigid - embed@np.linalg.inv(unit+anti)@embed.T
    k = (rigid-d)@np.linalg.inv(m*rigid+(1-m)*d)
    close("Ginsparg Wilson", d+d.T, 2*d.T@d)
    close("active complement", k, embed@np.linalg.inv(m*unit+anti)@embed.T)
    close("normal", k@k.T, k.T@k)
    gamma = np.tile([1, 1, -1, -1], g)
    close("gamma Hermitian", gamma[:, None]*k*gamma[None, :], k.T)
    # In full dimension d_x = (m/2) Tr Gamma K K* at the site.
    density = (m*gamma*np.diag(k@k.T)).reshape(g, 4).sum(1)
    close("diagonal trace", density, (gamma*np.diag(k)).reshape(g, 4).sum(1))
    close("signed index", 2*m*sum(density), 4*sign)
    log_p = np.linalg.slogdet(m*rigid+(1-m)*d)
    check("positive determinant", log_p[0] > 0)
    return k, density, log_p[1]


def derivatives(k, profile, m, a):
    # Interpolate the normalized, undivided massive polynomial of the doubled model.
    # det(I + z a Gamma f K) on one real block is the oriented square root on both.
    g = len(profile)
    u = np.exp(2j*np.pi*np.arange(4*g+3)/(4*g+3))
    r = m/(4*a)
    gamma_f = np.kron(profile, [1, 1, -1, -1])
    z = (r*u)[:, None, None]
    sol = np.linalg.det(np.eye(4*g) + z*a*gamma_f[None, :, None]*k)
    values = np.fft.fft(sol)/len(u)
    close("polynomial constant", values[0], 1.)
    close("no alias", values[4*g+1:], 0.)
    return values[1]/r, 2*values[2]/r**2


def location_energy(matrix, g):
    return (np.abs(matrix.reshape(g, 4, g, 4))**2).sum((1, 3))


def commutators(k, m, phase, weight):
    g = len(phase)
    sites = np.repeat(phase, 4)
    comm = sites[:, None]*k-k*sites[None, :]
    base = float(np.sum(weight*location_energy(k, g)))
    close("spatial commutator", np.vdot(comm, comm).real/2, base)
    for b in (m, 2*m, np.sqrt(m)):
        x = (b**2)*k@k.T
        f = x@np.linalg.inv(np.eye(4*g)+x)
        check("filter bound", np.sum(weight*location_energy(f, g)) <= b**2*base+1.e-9)
        lam = np.linalg.eigvalsh(f)
        check("smoothing", (lam >= -1.e-9) & (lam <= 1+1.e-9))
    p = (m**2)*k@k.T
    check("density filter", np.sum(weight*location_energy(p, g)) <= 4*m**2*base+1.e-9)


def sample(g, m):
    a = 1/g
    # Deliberate bias breaks reflection and translation symmetry in this example.
    data = [matrix(g, sign, m, scale) for sign, scale in
            [(1, .41), (-1, .78), (0, .65), (0, 1.1), (1, .51)]]
    prior = np.array([1., 5., 3., 1., 9.])
    lp = np.array([item[2] for item in data])
    probs = prior*np.exp(lp-max(lp))
    probs /= probs.sum()
    densities = np.stack([d for _, d, _ in data])

    def hessian(f):
        coeff = np.array([derivatives(k, f, m, a) for k, _, _ in data])
        close("first derivative", coeff[:, 0], a*(densities@f))
        linear, quadratic = probs@coeff
        return quadratic - linear**2, quadratic, np.real(linear)

    def var(f):
        x = densities@f
        return probs@((x-probs@x)**2)

    one = np.ones(g)
    h0, q0, l0 = hessian(one)
    missing_log = 0.
    missing_var = 0.
    for freq in range(1, g+1):
        phase = np.exp(2j*np.pi*freq*np.arange(g)/g)
        c, s = phase.real, phase.imag
        w = 1-np.outer(c, c)-np.outer(s, s)
        close("diagonal", np.diag(w), 0.)
        hc, qc, lc = hessian(c)
        hs, qs, ls = hessian(s)
        pressure = -h0+hc+hs
        for k, _, _ in data:
            commutators(k, m, phase, w)
        # Multiplicity two for both blocks and the 1/2 in the axial identity cancel.
        cost = probs@np.array([(w*location_energy(k, g)).sum() for k, _, _ in data])
        lhs = a*a*(cost+var(c)+var(s))
        close("Hessian identity", lhs, pressure+a*a*var(one))
        close("connected difference", pressure-(-q0+qc+qs), l0*l0-lc*lc-ls*ls)
        missing_log = max(missing_log, abs(lhs-(-q0+qc+qs+a*a*var(one))))
        missing_var = max(missing_var, a*a*(var(c)+var(s)))
    check("log required", missing_log > 1.e-9)
    check("nonzero variance", missing_var > 1.e-9)


def main():
    geometric()
    for g in (3, 5, 7, 10):
        for m in (.03, .1, .35):
            sample(g, m)
    print(f"PASS {sum(counts.values())} scalar checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
