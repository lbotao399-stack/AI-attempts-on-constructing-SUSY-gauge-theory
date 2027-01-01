"""Independent finite CAR checks for the closed-charge normalization.

All complex numbers in the matrix calculation are Gaussian integers.
The range guard bounds both components, including intermediate products,
far below the exact integer range of the binary representation.
"""

from fractions import Fraction
from itertools import product


def require(test, case):
    if not test:
        raise ValueError(f"ordered charge regression in {case}")


def matrix(f):
    a = tuple(tuple(f(i, j) for j in range(4)) for i in range(4))
    require(all(abs(z.real) < 2**16 and abs(z.imag) < 2**16
                and int(z.real) == z.real and int(z.imag) == z.imag
                for row in a for z in row), "exact Gaussian integer range")
    return a


def add(a, b):
    return matrix(lambda i, j: a[i][j] + b[i][j])


def scale(t, a):
    return matrix(lambda i, j: t * a[i][j])


def adj(a):
    return matrix(lambda i, j: a[j][i].conjugate())


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in range(4)))


def lower(bit):
    def entry(i, j):
        if not j & bit or i != j ^ bit:
            return 0
        return (-1)**((j & (bit-1)).bit_count())
    return matrix(entry)


unit = matrix(lambda i, j: int(i == j))
zero = scale(0, unit)
a0, a1 = lower(1), lower(2)


def block(k):
    a, b, c, d = k
    # From Q = 2 K a, the required bispinor is 2 K K*. Its time
    # component is the squared Frobenius norm of K.
    u = a*a.conjugate()+b*b.conjugate()
    v = c*c.conjugate()+d*d.conjugate()
    w = a*c.conjugate()+b*d.conjugate()
    h = int((u+v).real)
    p = 2*int(w.real), -2*int(w.imag), int((u-v).real)
    require(h*h >= sum(q*q for q in p), "forward spectrum")
    bis = ((h+p[2], p[0]-1j*p[1]), (p[0]+1j*p[1], h-p[2]))
    q = (add(scale(2*a, a0), scale(2*b, a1)), add(scale(2*c, a0), scale(2*d, a1)))
    # Original eps rotation and adjoint sign at T.a = 2.
    qb0 = (scale(-1, q[1]), q[0])
    q0 = tuple(scale(-1, adj(t)) for t in qb0)
    charge = (qb0[1], scale(-1, qb0[0]))
    bar = (scale(-1, q0[1]), q0[0])
    require(charge == q and bar == tuple(map(adj, q)), "physical frame")
    real = {(i, z): add(scale(z, charge[i]), scale(z.conjugate(), bar[i]))
            for i, z in product(range(2), (1, 1j))}
    require(all(r == adj(r) for r in real.values()), "symmetry")
    cost = zero
    second = zero
    for (i, z), r in real.items():
        cost = add(cost, mul(r, r))
        for (j, t), s in real.items():
            sr = mul(s, r)
            mixed = 2*(z*t.conjugate()*bis[i][j]+t*z.conjugate()*bis[j][i])
            require(add(sr, mul(r, s)) == scale(mixed, unit), "off-diagonal signs")
            second = add(second, mul(adj(sr), sr))
    require(cost == scale(8*h, unit), "first cost")
    require(second == scale(64*h*h, unit), "ordered second cost")
    return h, p


def main():
    # Enough rank-one, timelike and complex-flux examples to detect
    # an exchanged order, a lost conjugation or a dropped phase.
    cases = list(product((0, 1, 1j, 1+1j), repeat=4))
    counts = [0, 0, 0]
    complex_entry = 0
    for k in cases:
        h, p = block(k)
        counts[0 if not h else 1 if h*h == sum(q*q for q in p) else 2] += 1
        complex_entry += int(p[1] != 0)
    require(all(counts) and complex_entry > 0, "cone coverage")
    # In a direct sum of positive-energy blocks, H_j=2^j and
    # ||x_j||²=4^-j give a finite first and infinite second moment.
    x, y, z = (Fraction(0) for _ in range(3))
    for j in range(1, 65):
        mass = Fraction(1, 4**j)
        x += mass
        y += 8 * 2**j * mass
        z += 64 * 4**j * mass
        require(x < 1 and y < 8 and z == 64*j, "strict domain inclusion")
    print(f"PASS {16*len(cases)} ordered CAR identities, cone counts {counts}, "
          f"{complex_entry} imaginary off-diagonals and 64 domain cutoffs")


if __name__ == "__main__":
    main()
