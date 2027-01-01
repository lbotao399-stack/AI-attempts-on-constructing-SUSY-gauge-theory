"""Direct one-step Fourier checks for the comparison rows, standard library only."""

from cmath import exp, pi
from itertools import product, combinations

axes = range(4)
pairs = tuple(combinations(axes, 2))


def diag(a):
    return [[z if i == j else 0 for i in range(len(a))] for j, z in enumerate(a)]


def adj(a):
    return [[z.conjugate() for z in row] for row in zip(*a)]


def mul(*args):
    x = args[0]
    for y in args[1:]:
        assert len(x[0]) == len(y)
        yt = list(zip(*y))
        x = [[sum(u*v for u, v in zip(row, col)) for col in yt] for row in x]
    return x


def add(x, y, f=1):
    assert len(x) == len(y) and len(x[0]) == len(y[0])
    return [[a+f*b for a, b in zip(row, col)] for row, col in zip(x, y)]


def norm(x):
    return max(abs(z) for row in x for z in row)


def same(x, y):
    assert norm(add(x, y, -1)) <= 1e-10*(1+norm(x)+norm(y))


def diff(p):
    q = [exp(1j*x)-1 for x in p]
    curl = [[q[i]*(j == a)-q[j]*(i == a) for a in axes] for i, j in pairs]
    return q, curl


def step(p, side=3, power=6, kappa=1.7):
    q, d = diff(p)
    G = [1/kappa]*4
    aliases = []
    for l in product(range(-(side//2), side//2+1), repeat=4):
        z = [(x+2*pi*j)/side for x, j in zip(p, l)]
        a, c = diff(z)
        E = [sum(exp(1j*x*m) for m in range(side)) for x in z]
        b = 1
        for x in z:
            b *= (sum(exp(1j*x*m) for m in range(-(side//2), side//2+1))/side)**power
        f = diag([b*x for x in E])
        h = diag([b*E[i]*E[j] for i, j in pairs])
        same(mul(h, c), mul(d, f))
        delta = sum(abs(x)**2 for x in a)
        for i in axes:
            G[i] += abs(b*E[i])**2/(delta*side**4)
        aliases.append((l, b, delta, c, f, h))
    rho = sum(abs(x)**2/g for x, g in zip(q, G))
    H = diag([1/(rho*G[i]*G[j]) for i, j in pairs])
    K = mul(adj(d), H, d)
    Pi = mul(H, d, diag(G), adj(d))
    same(mul(Pi, Pi), Pi)
    same(mul(Pi, H, d), mul(H, d))
    P = add(diag([1]*6), Pi, -1)
    I = diag([1]*6)
    Z = add(diag([1/H[i][i] for i in range(6)]), mul(d, adj(d)), -1/kappa)
    target = mul(H, d)
    total = [[0]*6 for i in range(6)]
    for l, b, delta, c, f, h in aliases:
        w = abs(b)**2*rho/(side**4 * delta**2)
        T = add(mul(c, adj(f), adj(d)), mul(adj(h), P), w*delta)
        T = [[t/(delta*side**4) for t in row] for row in T]
        same(mul(adj(c), T), [[u/side**4 for u in row] for row in mul(adj(f), adj(d))])
        A = mul(c, adj(f), K)
        same(mul(T, target), [[u/(delta*side**4) for u in row] for row in A])
        total = add(total, mul(adj(T), T), side**4)
        if not any(l):
            s = delta*side**2
            R = [G[i]-abs(f[i][i])**2/(side**4*delta) for i in axes]
            D = add(I, mul(adj(h), H, h), -w/side**4)
            same(D, diag([1-(1-R[i]/G[i])*(1-R[j]/G[j]) for i, j in pairs]))
            inv = diag([1/h[i][i] for i in range(6)])
            rhs = add(mul(D, inv, d, diag(G)), mul(inv, d, diag(R)), -1)
            same(T, add(mul(rhs, adj(d)), adj(h), w/side**4))
            # At the bare step the incoming curvature metric is I.
            # Substituting the outgoing one in the divided term is
            # precisely the principal-alias error of the earlier native file.
            wrong = add(mul(H, D, inv, d, diag(G)), mul(inv, d, diag(R)), -1)
            bad = add(mul(wrong, adj(d)), adj(h), w/side**4)
            defect = add(mul(adj(c), bad), mul(adj(f), adj(d)), -1/side**4)
            assert norm(defect) > 1e-10
            assert s > 0
    Zfull = add(Z, total, -1)
    assert norm(mul(Zfull, target)) < 1e-10
    assert norm(mul(add(Z, total, -1/side**4), target)) > 1e-5
    return Zfull


if __name__ == "__main__":
    for p in ((1, 2, 0.3, -1.5), (0, -0.7, 0, 0), (3, 3.12, 0.4, 1.7)):
        step(p)
    errors = [norm(step([x/n for x in (1, 0.1, -0.5, 0.9)])) for n in (4, 8, 16, 32)]
    assert all(3.5 < a/b < 4.5 for a, b in zip(errors, errors[1:]))
    print("567 alias tests, principal cancellation, four quadratic scales and wrong-metric/adjoint controls passed")
