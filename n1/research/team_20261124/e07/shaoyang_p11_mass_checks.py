"""CPU checks for the P11 actual thermal-link mass-low counterexample.

No Wilson gauge integral is evaluated.  The all-N estimates are proved in
shaoyang_p11_low_ward_seam.md; these are exact finite path checks and full 4-spin
pairing checks.  Standard library only.  Quaternions represent w I-i v.sigma.
"""
from fractions import Fraction as F
import cmath
import itertools
import json
import math


ONE = (F(1), F(0), F(0), F(0))
Q = (F(3, 5), F(0), F(0), F(4, 5))
J = (F(0), F(1), F(0), F(0))


def qmul(q, r):
    w, x, y, z = q
    v, a, b, c = r
    return (w*v-x*a-y*b-z*c, w*a+x*v+y*c-z*b,
            w*b-x*c+y*v+z*a, w*c+x*b-y*a+z*v)


def qinv(q):
    return q[0], -q[1], -q[2], -q[3]


QPOW = (ONE, Q, qmul(Q, Q))


def link(x, mu, n, holonomy=True):
    if mu == 0:
        return J if holonomy and x[0] == n-1 else ONE
    if mu == 1:
        return QPOW[x[2] % 3]
    return ONE


def loop(x, steps, n, holonomy=True):
    x, result = list(x), ONE
    for mu, sign in steps:
        if sign == 1:
            u = link(x, mu, n, holonomy)
            x[mu] = (x[mu]+1) % n
        else:
            x[mu] = (x[mu]-1) % n
            u = qinv(link(x, mu, n, holonomy))
        result = qmul(result, u)
    return result


def clover(x, mu, nu, n, holonomy=True):
    paths = (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
             ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
             ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
             ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))
    values = [loop(x, path, n, holonomy) for path in paths]
    return tuple(sum(v[i]-qinv(v)[i] for v in values)/8
                 for i in range(4))


def zeros():
    return [[0j for _ in range(4)] for _ in range(4)]


def eye():
    return [[complex(i == j) for j in range(4)] for i in range(4)]


def matmul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(4))
             for j in range(4)] for i in range(4)]


def add(a, b):
    return [[a[i][j]+b[i][j] for j in range(4)] for i in range(4)]


def scale(c, a):
    return [[c*a[i][j] for j in range(4)] for i in range(4)]


def adj(a):
    return [[a[j][i].conjugate() for j in range(4)] for i in range(4)]


def transpose(a):
    return [[a[j][i] for j in range(4)] for i in range(4)]


def norm_f(a):
    return math.sqrt(sum(abs(z)**2 for row in a for z in row))


def column_norm_lower(a):
    return max(math.sqrt(sum(abs(a[i][j])**2 for i in range(4)))
               for j in range(4))


def gamma_matrices():
    pauli = (((0, 1), (1, 0)), ((0, -1j), (1j, 0)),
             ((1, 0), (0, -1)))
    # Pinned Wilson transfer basis, not a replacement Clifford convention.
    g0 = [[complex((1 if i < 2 else -1)*(i == j))
           for j in range(4)] for i in range(4)]
    result = [g0]
    for s in pauli:
        g = zeros()
        for i in range(2):
            for j in range(2):
                g[i][j+2], g[i+2][j] = 1j*s[i][j], -1j*s[i][j]
        result.append(g)
    for i, a in enumerate(result):
        assert adj(a) == a
        for j, b in enumerate(result):
            assert add(matmul(a, b), matmul(b, a)) == scale(2*(i == j), eye())
    return result


GAMMA = gamma_matrices()
EPSILON = ((0, 1), (-1, 0))
C = zeros()
for i in range(2):
    for j in range(2):
        C[i][j+2] = C[i+2][j] = EPSILON[i][j]
assert transpose(C) == scale(-1, C)
assert matmul(adj(C), C) == eye()
assert matmul(C, C) == scale(-1, eye())
assert C[0][1]*C[2][3]-C[0][2]*C[1][3]+C[0][3]*C[1][2] == -1
for gamma in GAMMA:
    assert matmul(C, gamma) == scale(-1, matmul(transpose(gamma), C))
G01, G12 = matmul(GAMMA[0], GAMMA[1]), matmul(GAMMA[1], GAMMA[2])
assert matmul(G01, G01) == scale(-1, eye())
assert matmul(G12, G12) == scale(-1, eye())
assert add(matmul(G01, G12), matmul(G12, G01)) == zeros()


def low_cutoff(r):
    """1-chi(r), one admissible smooth even cutoff for finite tests."""
    r = abs(r)
    if r <= .5:
        return 1.
    if r >= 1.:
        return 0.
    a, b = math.exp(-1/(r-.5)), math.exp(-1/(1-r))
    return b/(a+b)


def mass_pairing_per_volume(n, holonomy=True):
    """Full external 4x4 mass-low matrix, multiplied by g and divided by V.

    Exact reduction: all clovers are color3. Sources are independent of x1,x3
    and period3 in x2. Their nonconstant x2 Fourier modes have Wilson singular
    values >=sqrt(3)>b, hence their low factors vanish. No other source mode
    is omitted. The remaining temporal Fourier sum is evaluated here.
    """
    m, b = 1/(2592*n*n), n**(-1/8)
    offset = 0 if holonomy else .5
    p = [2*math.pi*(k+offset)/n for k in range(n)]
    sources = []
    for t in range(n):
        a = sum(2*clover((t, 0, k, 0), 0, 1, n, holonomy)[3]
                for k in range(3))/3
        c = sum(2*clover((t, 0, k, 0), 1, 2, n, holonomy)[3]
                for k in range(3))/3
        sources.append(scale(math.sin(math.pi*t/n),
                             add(scale(float(a), G01), scale(float(c), G12))))
    fourier = []
    for angle in p:
        value = zeros()
        for t, source in enumerate(sources):
            value = add(value, scale(cmath.exp(-1j*angle*t)/n, source))
        fourier.append(value)
    result = zeros()
    for k, angle in enumerate(p):
        w, s = 1-math.cos(angle), math.sin(angle)
        d2 = (m+w)**2+s*s
        low = low_cutoff(math.sqrt(d2)/b)
        dinv = scale(low/d2, add(scale(m+w, eye()), scale(-1j*s, GAMMA[0])))
        left = fourier[(-k-(0 if holonomy else 1)) % n]
        result = add(result, scale(m, matmul(matmul(left, dinv), fourier[k])))
    return result


def run():
    out = {"scope": "actual compact-link source functions; no gauge average",
           "quaternion_convention": "q=w I-i v.sigma; F^a=2 v_a",
           "exact_link_checks": [], "full_spin_pairings": []}
    e3 = (F(0), F(0), F(0), F(1))
    for n in (3, 6, 9, 12):
        magnetic = [2*clover((0, 0, k, 0), 1, 2, n)[3] for k in range(3)]
        assert magnetic == [F(4, 25), F(-8, 5), F(4, 25)]
        electric = []
        for t in range(n):
            components = [2*clover((t, 0, k, 0), 0, 1, n)[3] for k in range(3)]
            electric.append(sum(components)/3)
            for k in range(3):
                x = (t, 0, k, 0)
                for mu, nu in itertools.combinations(range(4), 2):
                    c = clover(x, mu, nu, n)
                    assert c[:3] == (0, 0, 0)
                    if (mu, nu) not in ((0, 1), (1, 2)):
                        assert c == (0, 0, 0, 0)
                for mu in range(4):
                    u = link(x, mu, n)
                    transported = qmul(qmul(u, e3), qinv(u))
                    physical_ap = -1 if mu == 0 and t == n-1 else 1
                    assert tuple(physical_ap*z for z in transported) == e3
        assert electric == [F(88, 625)]+[F(0)]*(n-2)+[F(-88, 625)]
        # Actual Wilson action (CW1), including the temporal01 seam plaquettes.
        # Multiplicity N^3/3 accounts for x1,x3 and each x2 residue class.
        action = F(0)
        for t in range(n):
            for k in range(3):
                for mu, nu in itertools.combinations(range(4), 2):
                    p = loop((t, 0, k, 0),
                             ((mu, 1), (nu, 1), (mu, -1), (nu, -1)), n)
                    action += 4*(1-p[0])*F(n**3, 3)
        assert action == F(208, 75)*n**4+F(7808, 1875)*n**3
        # A noncentral plaquette fixes only e3. This and W>=0 certify that
        # the complete D0 kernel has color dimension1 and spin dimension4.
        p = loop((0, 0, 0, 0), ((1, 1), (2, 1), (1, -1), (2, -1)), n)
        assert p[1] == p[2] == 0 and p[3] != 0
        rotation = []
        for axis in range(3):
            e = tuple(F(int(i == axis+1)) for i in range(4))
            rotation.append(qmul(qmul(p, e), qinv(p))[1:])
        minor = ((rotation[0][0]-1)*(rotation[1][1]-1)
                 - rotation[0][1]*rotation[1][0])
        assert minor != 0 and rotation[2] == (0, 0, 1)
        # Finite check of the all-momentum analytic gap identity.
        smallest = float("inf")
        for k in itertools.product(range(n), repeat=4):
            if k == (0, 0, 0, 0):
                continue
            u = [math.sin(math.pi*j/n)**2 for j in k]
            w = 2*sum(u)
            d2 = w*w+sum(math.sin(2*math.pi*j/n)**2 for j in k)
            rhs = 4*sum(u)+8*sum(u[i]*u[j] for i in range(4) for j in range(i+1, 4))
            assert abs(d2-rhs) < 1e-12
            smallest = min(smallest, d2)
        assert abs(smallest-4*math.sin(math.pi/n)**2) < 1e-12
        out["exact_link_checks"].append({"N": n,
            "F12_T3": list(map(str, magnetic)),
            "F01_spatial_means": list(map(str, electric)),
            "Wilson_action_exact": str(action),
            "noncentral_fixed_plane_minor": str(minor),
            "periodic_Cartan_nonzero_gap": math.sqrt(smallest)})
    assert F(1024, 16875)-F(1, 216) > F(1, 20)
    out["uniform_lower_margin_at_N3"] = str(F(1024, 16875)-F(1, 216)-F(1, 20))
    out["mass_to_threshold_exponent"] = str(F(-2)+F(1, 8))
    out["Wilson_action_formula"] = "(208/75) N^4 + (7808/1875) N^3"
    # The kernel source factor m² exp[-eta C^-1 eta/(2m)] uses the
    # pinned C (Pf C=-1, C^-1=-C). Direct exterior multiplication
    # checks the actual coefficient; changing the source orientation changes
    # its sign, never the nonzero saturation statement.
    def wedge(a, b):
        result = {}
        for u, x in a.items():
            for v, y in b.items():
                if set(u) & set(v):
                    continue
                sign = (-1)**sum(i > j for i in u for j in v)
                k = tuple(sorted(u+v))
                result[k] = result.get(k, F(0))+sign*x*y
        return result
    bilinear = {(0, 3): F(1), (1, 2): F(-1)}
    assert wedge(bilinear, bilinear) == {(0, 1, 2, 3): F(-2)}
    out["kernel_source_polynomial"] = "m^2 + m(eta03-eta12) - eta0123"
    out["quartic_saturation_at_m0"] = "-1 (pinned C and eta0,eta1,eta2,eta3 order)"
    for n in (3, 6, 9, 12, 24, 48, 96):
        m, b = 1/(2592*n*n), n**(-1/8)
        assert m < b/2
        a = -88*math.sin(math.pi/n)/(625*n)
        c = -32/(75*n*math.tan(math.pi/(2*n)))
        assert c*c >= 1024/16875-1e-15
        cf = add(scale(a, G01), scale(c, G12))
        target = scale(-(a*a+c*c), eye())
        assert norm_f(add(matmul(cf, cf), scale(-1, target))) < 1e-14
        actual = mass_pairing_per_volume(n)
        error = norm_f(add(actual, scale(-1, target)))
        upper = 144*m/(2*math.sin(math.pi/n))
        # Frobenius<=sqrt(4)*operator norm; do not identify the two norms.
        assert error <= 2*upper+1e-13
        norm_lower = column_norm_lower(actual)
        assert norm_lower > 1/20
        control = mass_pairing_per_volume(n, holonomy=False)
        control_bound = 144*m/(2*math.sin(math.pi/(2*n)))
        # Frobenius<=sqrt(4)*operator norm; keep this factor explicit.
        assert norm_f(control) <= 2*control_bound+1e-13
        out["full_spin_pairings"].append({"N": n, "m": m, "b": b,
            "A": a, "B": c, "zero_mode_scalar_magnitude": a*a+c*c,
            "full_mass_low_norm_lower_over_V": norm_lower,
            "remainder_frobenius_over_V": error,
            "proved_remainder_operator_bound_over_V": upper,
            "identity_seam_control_frobenius_over_V": norm_f(control),
            "control_operator_bound_over_V": control_bound})
    out["result"] = "PASS"
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
