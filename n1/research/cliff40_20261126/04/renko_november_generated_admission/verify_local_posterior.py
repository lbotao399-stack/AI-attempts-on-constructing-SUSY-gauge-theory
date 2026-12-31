"""Exact finite checks for the local posterior barrier, not Haar simulation."""
from fractions import Fraction as F
from itertools import product


def mul(a, b):
    w, x, y, z = a
    v, i, j, k = b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def stereographic(x, y, z):
    x, y, z = F(x), F(y), F(z)
    s = x*x+y*y+z*z
    return ((1-s)/(1+s), 2*x/(1+s), 2*y/(1+s), 2*z/(1+s))


I = (F(1), F(0), F(0), F(0))
checks = 0


def check(statement):
    global checks
    assert statement
    checks += 1


def ordered_product(items):
    out = I
    for q in items:
        out = mul(out, q)
    return out


# The exact ODE comparison numerator for A(h) - h/(h+4).
for n in range(1, 81):
    h = F(n, 7)
    ell = h/(h+4)
    residual = 1-ell*ell-3*ell/h-4/(h+4)**2
    check(residual == 5*h/(h+4)**2)
    check(residual > 0)

# Exact fourth moments on S^3 and the small-h derivative of A.
check(F(1, 4) == F(3, 24)+3*F(1, 24))
check(4*(1-F(1, 4)) == 3)
check(F(12, 4) == 3)
check(F(3, 1)/(1+2*F(1295, 2)) == F(1, 432))
check(F(1295, 2) == F(6475, 10))

# Finite-beta energy bookkeeping used in the Astra theorem.
p = F(1, 2304)
energy_cap = p+F(1, 4608)+F(1, 4608)
check(energy_cap == F(1, 1152))
check(2*energy_cap == F(1, 24)**2)
face_price = 6*F(1, 24)
check(face_price == F(1, 4))
moment_floor = ((2-face_price)/4)**2
check(moment_floor == F(49, 256))
check(moment_floor > F(1, 432))
check(moment_floor/F(1, 432) == F(1323, 16))

# Noncentral versus central SU(2) controls; squared adjoint op distance
# is 4(1-q_0^2), while fundamental chord squared is 2(1-q_0).
for q, expected_a2, expected_c2 in [
    ((F(0), F(0), F(0), F(1)), F(2), F(4)),
    ((F(-1), F(0), F(0), F(0)), F(4), F(0)),
    (I, F(0), F(0)),
]:
    check(mul(q, inv(q)) == I)
    check(2*(1-q[0]) == expected_a2)
    check(4*(1-q[0]*q[0]) == expected_c2)
check(p < F(4, 1)/(4*9*2))

# Exact noncommutative filling of a 3x3 fine plaquette square.
# Link products transport their terminal vertex back to their initial one.
# A comb-tree gauge makes all horizontal and left boundary links identity.
L = 3
for seed in range(1, 5):
    horizontal = {}
    vertical = {}
    for x, y in product(range(L), range(L+1)):
        horizontal[x, y] = stereographic(F(seed+x+1, 7), F(y+1, 9), F(x-y, 11))
    for x, y in product(range(L+1), range(L)):
        vertical[x, y] = stereographic(F(y+seed, 8), F(x+1, 7), F(x+y+1, 13))
    gauge = {(0, 0): I}
    for y in range(1, L+1):
        gauge[0, y] = mul(gauge[0, y-1], vertical[0, y-1])
    for y in range(L+1):
        for x in range(1, L+1):
            gauge[x, y] = mul(gauge[x-1, y], horizontal[x-1, y])
    transformed_v = {}
    faces = {}
    for x, y in product(range(L), range(L+1)):
        check(mul(mul(gauge[x, y], horizontal[x, y]), inv(gauge[x+1, y])) == I)
    for x, y in product(range(L+1), range(L)):
        transformed_v[x, y] = mul(mul(gauge[x, y], vertical[x, y]), inv(gauge[x, y+1]))
        if x == 0:
            check(transformed_v[x, y] == I)
    for x, y in product(range(L), repeat=2):
        raw_face = ordered_product((horizontal[x, y], vertical[x+1, y],
                                    inv(horizontal[x, y+1]), inv(vertical[x, y])))
        faces[x, y] = mul(mul(gauge[x, y], raw_face), inv(gauge[x, y]))
        check(faces[x, y] == mul(transformed_v[x+1, y], inv(transformed_v[x, y])))
    boundary = ordered_product(
        [horizontal[x, 0] for x in range(L)]
        + [vertical[L, y] for y in range(L)]
        + [inv(horizontal[x, L]) for x in reversed(range(L))]
        + [inv(vertical[0, y]) for y in reversed(range(L))])
    filling = ordered_product(faces[x, y] for y in range(L) for x in reversed(range(L)))
    check(boundary == filling)
    # This negative control catches silently replacing the nonabelian
    # ordered, conjugated filling by an unordered plaquette sum/product.
    wrong_order = ordered_product(faces[x, y] for y in range(L) for x in range(L))
    check(boundary != wrong_order)

print(f"PASS: {checks} exact rational checks.")
print("Checks cover ODE algebra, moment/energy constants, central negative control,")
print("and 4 noncommuting 3x3 filling fixtures with an ordering negative control.")
print("No actual posterior integral was numerically sampled; no Lean compilation.")
