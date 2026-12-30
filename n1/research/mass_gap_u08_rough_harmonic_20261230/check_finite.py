"""Finite complete-matrix diagnostics on the 2^4 AP lattice, with NumPy."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy


BUILDER = Path(__file__).resolve().parents[1] / "mass_gap_u12_link_differentiation_20261229/check_links.py"
if sha256(BUILDER.read_bytes()).hexdigest() != "b4e3db94e872b3a4f231f38b3a3d6b1c2de448735065646fff16ec49d8de7d41":
    raise ValueError("unexpected AP link builder")
lib = runpy.run_path(str(BUILDER))
np, adj = lib["np"], lib["adjoint"]
eye, axes, charge = lib["Id"], lib["axes"], lib["C"]
sites, dirs = lib["sites"], lib["dirs"]
links = [(s, mu) for s in sites for mu in dirs]
zeros = {key: np.zeros((2, 2), complex) for key in links}
rules = [lib["quadrature"](n) for n in (72, 112)]
spacing, rho, beta = 0.5, 0.004, 37.
mass = spacing * rho
direction = np.array([1., -2., 2., 0.]) / 3
counts, errors = Counter(), {}


def compare(name, x, y, tol=2e-9):
    err = float(np.max(np.abs(x-y))/max(1., np.max(np.abs(y))))
    if not err <= tol:
        raise AssertionError((name, err, tol))
    counts[name] += 1
    errors[name] = max(errors.get(name, 0.), err)


def configurations():
    """Dimensionless Lie algebra coefficients. No Fourier smoothing."""
    rng = np.random.default_rng(3052099)
    flat = {key: (axes[0], 0.) for key in links}
    sparse = dict(flat)
    sparse[links[1]] = (axes[0], 0.0006)
    sparse[links[-3]] = (axes[1], -0.0004)
    dense = {k: (axes[rng.integers(3)], rng.uniform(-0.00016, 0.00016)) for k in links}
    return {"flat": flat, "sparse": sparse, "dense": dense}


def matrices(background, displacement):
    U = {}
    angles = np.pi/4 + spacing*displacement
    for key in links:
        _, mu = key
        U[key] = lib["rotor"](axes[2], angles[mu]) @ lib["rotor"](*background[key])
    H, _ = lib["wilson"](U, zeros)
    D = lib["via_spectrum"](H)
    compare("GW", adj(D) @ D, (D + adj(D))/2)
    A = mass*eye + (1-mass)*D
    compare("skew", (charge @ A).T, -charge @ A)
    return U, D, A


def gauge(U):
    cost = 0.
    for s in sites:
        for mu, nu in lib["combinations"](dirs, 2):
            p, dp = lib["plaquette"](U, zeros, s, mu, nu)
            t, _ = lib["angle"](p, dp)
            if not 0 <= t < lib["cap"]:
                raise AssertionError("expected an interior plaquette")
            c, d = (lib["collar"](t, rule)[0] for rule in rules)
            compare("collar quadrature", c/d, 1.)
            cost += beta*(np.trace(p).real-2)/2 + np.log(d)
    return cost


def split(D):
    s, basis = np.linalg.eigh(adj(D) @ D)
    if not s[7] < 0.01 < s[8]:
        raise AssertionError("rank-eight separation")
    return np.sqrt(np.maximum(s, 0.)), basis[:, :8], basis[:, 8:]


def logabs(A):
    # Cross-check two decompositions. Reject a non-finite or singular
    # matrix explicitly, including at the central flat toron.
    singular = np.linalg.svd(A, compute_uv=False)
    if not np.isfinite(singular).all() or not singular.min() > 1e-10:
        raise AssertionError("determinant block is singular or non-finite")
    triangular = np.linalg.qr(A, mode="r")
    value = np.log(np.abs(np.diag(triangular))).sum()
    compare("QR vs SVD", value, np.log(singular).sum())
    return value


def fourth(A):
    gram = A @ adj(A)
    return np.vdot(gram, gram).real


def compare_weights(A, F, data):
    """Evaluate the actual row trace, then the fourth-power site bound."""
    Q = eye-F
    G = np.linalg.inv(F+Q @ A @ Q) - F
    X = G @ adj(G)
    b = np.array([sum(data[s, mu][1]**2 for mu in dirs)**0.5 for s in sites])
    blocks = (np.abs(X)**2).reshape(len(sites), 12, -1).sum(axis=(1, 2))
    compare("flat site mass", blocks, np.full(len(sites), fourth(G)/len(sites)))
    lhs = len(sites)*fourth(np.repeat(b, 12)[:, None]*G)
    rhs = (b**4).sum()*fourth(G)
    if not lhs <= rhs*(1+2e-10):
        raise AssertionError(("site bound", lhs, rhs))


def check_at(data, displacement, F, high0):
    U, D, A = matrices(data, displacement)
    c, low, high = split(D)
    P = low @ adj(low)
    d = np.sqrt(mass**2+(1-mass**2)*c**2)
    W = P @ F + (eye-P) @ (eye-F)
    compare("bridge", P @ W, W @ F)
    compare("commutator", A @ W-W @ A, (2*P-eye) @ (A @ F-F @ A))
    B = np.linalg.solve(W, A @ W)
    K = adj(high0) @ A @ high0
    Kprime = adj(high0) @ B @ high0
    high_log = logabs(adj(high) @ A @ high)/2
    compare("invariant high", high_log, logabs(Kprime)/2)
    compare("high quotient", high_log-logabs(K)/2, logabs(np.linalg.solve(K, Kprime))/2)
    compare("normal high", high_log, np.log(d[8:]).sum()/2)
    X = adj(low) @ D @ low
    Y = np.linalg.solve(np.eye(8)-X, X)/spacing
    compare("Cayley", adj(Y), -Y)
    s = np.sort(np.linalg.svd(Y, compute_uv=False))
    compare("quartets", s, np.repeat(s[::4], 4))
    cayley = (spacing*s)**2
    compare("low height", c[:8]**2, cayley/(1+cayley))
    compare("low Pfaffian", logabs(A)/2-high_log, 2*np.log(d[[0, 4]]).sum())
    return np.array([gauge(U), high_log])


def main():
    examples = configurations()
    _, D0, _ = matrices(examples["flat"], 0*direction)
    c0, low, high = split(D0)
    F = low @ adj(low)
    compare("flat kernel", c0[:8]**2, np.zeros(8))
    for name, data in examples.items():
        _, D, A = matrices(examples["flat"], 0.05*direction)
        _, low, _ = split(D)
        compare("fixed mask", low @ adj(low), F)
        compare_weights(A, F, data)
        values = {k: check_at(data, k*0.025*direction, F, high) for k in range(-2, 3)}
        half = values[1]+values[-1]-2*values[0]
        full = values[2]+values[-2]-2*values[0]
        if not np.isfinite(full).all() or not full.sum() >= -2:
            raise AssertionError("endpoint floor failed at sampled points")
        print(name, "second differences [gauge, high]", half, full)
    for key in sorted(counts):
        print(key, counts[key], f"{errors[key]:.3g}")
    print("PASS", sum(counts.values()), "comparisons on 192-dimensional matrices, NumPy", np.__version__)


if __name__ == "__main__":
    main()
