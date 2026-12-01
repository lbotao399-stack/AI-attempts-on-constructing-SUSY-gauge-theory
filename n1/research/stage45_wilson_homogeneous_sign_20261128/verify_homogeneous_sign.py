"""Exact rational sign certificate for a smooth homogeneous thermal field."""

from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt

N = 432
T = F(9820671690445, 10**17)
DATA = (
    (2171562118315, 0, 2756480028216),
    (4391952804799, 281855173050, -2597774556302),
    (-262701552224, -1276439014020, -400275661707),
    (13529764763, 59347174244, 1191635501448),
)


def quat(stereo):
    x = [F(n, 10**15) for n in stereo]
    s = sum(a*a for a in x)
    return ((1-s)/(1+s), *(2*a/(1+s) for a in x))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def quaternion_product(q, r):
    a, x = q[0], q[1:]
    b, y = r[0], r[1:]
    return (a*b-sum(v*w for v,w in zip(x,y)),
            *(a*v+b*u+w for u,v,w in zip(x,y,cross(x,y))))


def inverse(q):
    return (q[0], *(-a for a in q[1:]))


def adjoint(q):
    columns = []
    for j in range(3):
        e = (F(0), *(F(i==j) for i in range(3)))
        columns.append(quaternion_product(quaternion_product(q,e),inverse(q))[1:])
    return list(zip(*columns))


def arctan_bounds(k, terms):
    a = sum(F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(terms))
    b = a + F((-1)**terms, (2*terms+1)*k**(2*terms+1))
    return min(a,b), max(a,b)


def pi_center():
    x0,x1 = arctan_bounds(5,30)
    y0,y1 = arctan_bounds(239,30)
    lo,hi = 16*x0-4*y1, 16*x1-4*y0
    center = F("3.1415926535897932384626433832795028841971")
    assert center-F(1,10**39) < lo < hi < center+F(1,10**39)
    return center


PI = pi_center()
TRIG_ERROR = F(1,10**24)


def trig(j):
    x = PI*j/N
    assert abs(x)<F(1,10)
    c = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(12))
    s = sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(12))
    assert abs(x)**24/factorial(24) + F(1,10**39) < F(1,10**25)
    # Round downward on a common grid for smaller exact elimination inputs.
    grid = 10**25
    return F(c*grid//1, grid), F(s*grid//1, grid)


def sqrt_upper(x):
    scale = 10**26
    return F(isqrt(x.numerator * scale**2 // x.denominator) + 1, scale)


def wilson_cost_lower(q, cs):
    c, s = cs
    c_upper = c + TRIG_ERROR
    abs_s_upper = abs(s) + TRIG_ERROR
    v_sq = sum(a*a for a in q[1:])
    c_rot = 1 - 2*v_sq
    s_rot_upper = 2 * abs(q[0]) * sqrt_upper(v_sq)
    assert c_rot > 0
    return 1 - max(c_upper, c_upper*c_rot + abs_s_upper*s_rot_upper)


def add(z, w):
    return (z[0]+w[0], z[1]+w[1])


def scale(z, c):
    return (z[0]*c, z[1]*c)


def mul(z, w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])


def conj(z):
    return (z[0], -z[1])


I2 = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
MINUS_I_PAULI = (
    (((0, 0), (0, -1)), ((0, -1), (0, 0))),
    (((0, 0), (-1, 0)), ((1, 0), (0, 0))),
    (((0, -1), (0, 0)), ((0, 0), (0, 1))),
)


def hermitian_symbol(rots, phases):
    w = [[(F(4*(i==j)), F(0)) for j in range(3)] for i in range(3)]
    off = [[(F(0), F(0)) for _ in range(6)] for _ in range(6)]
    for r, (c, s), spin in zip(rots, phases, (I2, *MINUS_I_PAULI)):
        for i, j in product(range(3), repeat=2):
            sym = (r[i][j]+r[j][i])/2
            skew = (r[i][j]-r[j][i])/2
            a = (c*skew, s*sym)
            # W is complex Hermitian, with an imaginary antisymmetric part.
            w[i][j] = add(w[i][j], (-c*sym, -s*skew))
            for u, v in product(range(2), repeat=2):
                row, col = 3*u+i, 3*v+j
                off[row][col] = add(off[row][col], mul(spin[u][v], a))
    h = [[(F(0), F(0)) for _ in range(12)] for _ in range(12)]
    for i, j in product(range(6), repeat=2):
        if i//3 == j//3:
            wij = w[i%3][j%3]
            if i == j:
                wij = add(wij, (-T, F(0)))
            h[i][j] = wij
            h[i+6][j+6] = scale(wij, -1)
        h[i][j+6] = off[i][j]
        h[j+6][i] = conj(off[i][j])
    return h


def inertia(h, shift):
    a = [row[:] for row in h]
    for i in range(len(a)):
        a[i][i] = add(a[i][i], (shift, F(0)))
    negative = 0
    for i in range(len(a)):
        pivot, imaginary = a[i][i]
        assert imaginary == 0 and pivot != 0
        negative += pivot < 0
        for j in range(i+1, len(a)):
            multiplier = scale(a[j][i], -1/pivot)
            for k in range(j, len(a)):
                a[j][k] = add(a[j][k], mul(multiplier, a[i][k]))
                a[k][j] = conj(a[j][k])
    return negative


def main():
    assert 0 < T < F(1, 5184)
    qs = [quat(d) for d in DATA]
    assert all(sum(a*a for a in q) == 1 for q in qs)
    plaq_distance_sq = []
    for mu in range(4):
        for nu in range(mu+1, 4):
            q, r = qs[mu], qs[nu]
            qrqi = quaternion_product(quaternion_product(q, r), inverse(q))
            commutator = quaternion_product(qrqi, inverse(r))
            plaq_distance_sq.append(2*(1-commutator[0]))
    assert 0 < max(plaq_distance_sq) < F(9, 4*10**8)

    # If |j| >= 12 in any direction, the reverse triangle inequality
    # for 1 - exp(i*p)*R already gives a positive Hermitian part.
    for q in qs:
        difference = F(24, N) - 2*sum(abs(a) for a in q[1:])
        assert difference > 0 and difference**2/2 > T
    phases = {j: trig(j) for j in range(-11, 12)}
    lower = [{j: wilson_cost_lower(q, cs) for j, cs in phases.items()} for q in qs]
    rots = [adjoint(q) for q in qs]
    shifts = F(1, 10**13)
    assert shifts > 12*TRIG_ERROR
    spatial_indices = range(-10, 11, 2)
    shortlist = []
    for momenta in product(range(1, 12, 2), spatial_indices, spatial_indices, spatial_indices):
        if sum(lower[mu][j] for mu, j in enumerate(momenta)) <= T:
            h = hermitian_symbol(rots, [phases[j] for j in momenta])
            n_minus = inertia(h, -shifts)
            n_plus = inertia(h, shifts)
            assert n_minus == n_plus
            shortlist.append((momenta, n_plus))
    odd = [js for js, n in shortlist if (n-6) % 2]
    assert odd == [(1, 2, 0, 0)]
    print(f"N={N}, t={float(T):.14g}, max fundamental plaquette distance "
          f"{float(max(plaq_distance_sq))**0.5:.9g}")
    print(f"{len(shortlist)} exact Hermitian inertia checks: {shortlist}")
    print("Full oriented Wilson adjoint Majorana Pfaffian: negative")


if __name__ == "__main__":
    main()
