"""Exact Wilson square, transported thermal frame and edge multiplicities."""

from itertools import combinations

import sympy as sp


def check_wilson_square():
    one = sp.eye(2)
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    gamma = [sp.kronecker_product(pauli[0], p) for p in pauli]
    gamma.append(sp.kronecker_product(pauli[1], one))
    identity = sp.eye(12)
    rotations = (sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),
                 sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                 sp.diag(-1, 1, -1), sp.diag(1, -1, -1))
    hops, real_parts, odd_parts = [], [], []
    for axis, (matrix, color) in enumerate(zip(gamma, rotations)):
        shift = sp.kronecker_product(sp.eye(4), (-1 if axis == 0 else 1) * color)
        spin = sp.kronecker_product(matrix, sp.eye(3))
        real_parts.append(identity - (shift + shift.H)/2)
        odd_parts.append(spin * (shift - shift.H)/2)
        hop = (identity-spin)*shift/2 + (identity+spin)*shift.H/2
        assert hop.H * hop == identity
        hops.append(hop)
    zero = sp.zeros(12)
    w = sum(real_parts, zero)
    odd = sum(odd_parts, zero)
    d0 = 4*identity - sum(hops, zero)
    assert d0 == w + odd and odd.H == -odd
    squares = sum(((x-y).H*(x-y) for x, y in combinations(hops, 2)), zero)
    assert squares == 8*w - d0.H*d0 and squares != zero
    spin_terms = w*odd - odd*w - sum((x*y+y*x for x, y in combinations(odd_parts, 2)), zero)
    assert spin_terms != zero
    for m in (sp.Rational(-1, 2592), 0, sp.Rational(1, 2592)):
        d = d0 + m*identity
        expanded = (m**2*identity + 2*(1+m)*w + w*w
                    - sum((x*x for x in real_parts), zero) + spin_terms)
        assert expanded == d.H*d


def check_thermal_frame():
    n = 4
    # A normalized two-site bump and noncommuting color transports, with the
    # unwrapped root chart acquiring the antiperiodic sign across the seam.
    bump = (sp.Rational(3, 5), sp.Rational(4, 5))
    rotations = (sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]]), sp.diag(-1, 1, -1))
    frame = sp.zeros(3*n)
    band = sp.zeros(3*n)
    for root in range(n):
        for k in range(n):
            thermal_phase = (1+sp.I)/sp.sqrt(2) * sp.I**k
            for i in range(3):
                packet = sp.zeros(3*n, 1)
                for offset, value in enumerate(bump):
                    site = (root+offset) % n
                    seam = -1 if root+offset >= n else 1
                    color = rotations[root % 2]**offset * sp.eye(3)[:, i]
                    packet[3*site:3*site+3, 0] = seam * value * thermal_phase**offset * color
                frame += packet*packet.H/n
                if k in (0, 3):
                    band += packet*packet.H/n
    assert sp.simplify(frame - sp.eye(3*n)) == sp.zeros(3*n)
    for x in range(n):
        y = (x+1) % n
        transport = (-1 if y == 0 else 1) * rotations[x % 2]
        kernel = transport.H * band[3*y:3*y+3, 3*x:3*x+3]
        low_fourier = sp.sqrt(2)/4
        assert sp.simplify(kernel - low_fourier*bump[0]*bump[1]*sp.eye(3)) == sp.zeros(3)


def check_projector_excess():
    energy = sp.diag(-12, sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 2), 3)
    spectral = sp.diag(0, 1, 1, 0, 0)
    rotation = sp.eye(5)
    c, s = sp.Rational(3, 5), sp.Rational(4, 5)
    rotation[2, 2], rotation[2, 4] = c, s
    rotation[4, 2], rotation[4, 4] = -s, c
    trial = rotation * spectral * rotation.T
    excess = sp.trace((trial-spectral)*(energy-sp.eye(5)))
    assert excess == (3-sp.Rational(1, 2))*s**2
    assert sp.trace((spectral-trial)**2) == 2*s**2
    assert excess >= sp.trace(trial*sp.diag(0, 0, 0, 0, 1))


def check_edge_constants():
    m = sp.Symbol("m", real=True)
    kinetic_count = 12 * sp.pi**2/2 * 4/(2*sp.pi)**4
    paired = sp.factor(kinetic_count/(2*(2*(1+m))**2))
    assert sp.factor(paired - 3/(16*sp.pi**2*(1+m)**2)) == 0
    assert sp.factor(paired/(6*m**2) - 1/(32*sp.pi**2*m**2*(1+m)**2)) == 0
    assert sp.factor(paired.subs(m, 0)/4) == 3/(64*sp.pi**2)
    # A shifted count charges every wrong sign, including a physical zero.
    m0, width = sp.Rational(1, 5), sp.Rational(1, 100)
    levels = [-m0, -m0/2, 0, m0/2, m0, sp.Rational(3, 10)]
    def count(pred):
        return sum(1 for v in levels if pred(v))
    for sign in (-1, 1):
        left = count(lambda v: v*v + (2*width if sign*v <= 0 else 0) <= m0*m0+width)
        right = count(lambda v: sign*v > 0 and v*v <= m0*m0+width)
        right += count(lambda v: sign*v <= 0 and v*v <= m0*m0-width)
        assert left == right


if __name__ == "__main__":
    check_wilson_square()
    check_thermal_frame()
    check_projector_excess()
    check_edge_constants()
    print("Three exact noncommuting Wilson squares, four unitary hops, "
          "48 thermal packets, four transported kernel blocks, the projector excess, "
          "both signed count identities and edge constants passed")
