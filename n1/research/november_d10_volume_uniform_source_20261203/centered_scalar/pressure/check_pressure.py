"""Exact finite checks for the centered pressure estimate. Run with Python and SymPy."""
from fractions import Fraction
from functools import cache
from itertools import product

import sympy as sp


def verify_hole_contact_and_radial_contraction():
    w = sp.Matrix([[2, -1], [-1, 2]])
    x = sp.diag(4, 1)
    x_sqrt = sp.diag(2, 1)
    profile = sp.diag(3, -2)
    b = w + x
    excess = x * profile**2 - x * profile * b.inv() * x * profile
    reconstructed = profile * x_sqrt * (sp.eye(2) - x_sqrt * b.inv() * x_sqrt) * x_sqrt * profile
    assert excess == reconstructed == sp.Matrix([[180, 24], [24, 44]]) / 17
    assert excess.det() == sp.Rational(432, 17)
    phases = (sp.I, (3 + 4*sp.I)/5, sp.Integer(-1), -sp.I)
    for phase in phases:
        numerator = w + x * sp.diag(phase**3, phase**-2)
        deficit = (b - numerator.H * b.inv() * numerator).applyfunc(sp.simplify)
        assert deficit.is_hermitian and deficit[0, 0] >= 0 and deficit[1, 1] >= 0
        assert deficit.det() >= 0
    print("Heterogeneous hole excess and four noncommuting complex relative contractions passed.")


def verify_folded_time_count():
    cases = 0
    for n in range(2, 51):
        for d in range(1, n//2 + 1):
            for ratio in (Fraction(1, 3), Fraction(3, 4), Fraction(1)):
                kernel = [ratio**j + ratio**(n-j) for j in range(n)]
                assert sum(kernel) >= min(n, 2*d + 1) * kernel[d]
                cases += 1
    print(f"{cases} rational folded-time count checks passed, including equal energies.")


sigma = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
gamma = tuple(sp.kronecker_product(sigma[0], item) for item in sigma) + (
    sp.kronecker_product(sigma[1], sp.eye(2)),)
momenta = {1: (sp.Integer(1), sp.Integer(-1)), -1: (sp.I, -sp.I)}


@cache
def flat_det(xpair, seams):
    """One Dirac color on a flat 2^4 Wilson cube, with variation on axis zero.

    Three identical adjoint colors at identity links and the Majorana square
    root raise a positive determinant to 3/2, preserving the comparison.
    At complex mass the absolute determinant still tests the square modulus.
    """
    identity = sp.eye(4)
    shift = sp.Matrix([[0, 1], [seams[0], 0]])
    base = sp.kronecker_product(sp.diag(*(value - 1 for value in xpair)), identity)
    base += sp.kronecker_product(sp.eye(2) - (shift + shift.T)/2, identity)
    base += sp.kronecker_product((shift - shift.T)/2, gamma[0])
    total = sp.Integer(1)
    for waves in product(*(momenta[seam] for seam in seams[1:])):
        block = sp.zeros(4)
        for axis, wave in enumerate(waves, start=1):
            block += (1 - (wave + sp.conjugate(wave))/2)*identity
            block += (wave - sp.conjugate(wave))*gamma[axis]/2
        matrix = (base + sp.kronecker_product(sp.eye(2), block)).applyfunc(sp.cancel)
        assert not matrix.has(sp.Float)
        total *= matrix.det(method="domain-ge")
    return sp.factor(total)


def verify_three_spatial_axis_switches():
    physical = (1, 1, 1, -1)
    first = (-1, 1, 1, -1)
    second = (-1, -1, 1, -1)
    all_ap = (-1, -1, -1, -1)
    original = flat_det((2, 3), physical)
    assert original > 0
    copies = [(2, 2), (3, 3)]
    assert original**2 <= sp.prod(flat_det(pair, first) for pair in copies)
    for pair in copies:
        assert 0 < flat_det(pair, first) <= flat_det(pair, second) <= flat_det(pair, all_ap)
    assert original**2 <= sp.prod(flat_det(pair, all_ap) for pair in copies)
    rotation = (3 + 4*sp.I)/5
    complex_det = flat_det((2*rotation, 3*rotation**2), physical)
    assert sp.simplify(complex_det*sp.conjugate(complex_det)) <= original**2
    print("Flat 2^4 Wilson cube passed all three seam changes, profile dissemination, and radial phase.")


def verify_colored_wilson_loop_subtraction():
    # A finite two-history gauge fixture. It tests the loop identities, with
    # the positive Majorana determinant and time seam explicit on each field.
    n, separation = 12, 5
    x = sp.Rational(3, 2)
    prof = (2, -1)
    s2 = sum(f*f for f in prof)
    b_spatial = sp.Matrix([[x+1, -1], [-1, x+1]])
    blocks, single_pf = {}, {}
    for color_sign in (1, -1):
        shift = sp.zeros(n)
        for j in range(n-1):
            shift[j, j+1] = 1
        shift[n-1, 0] = -color_sign
        # Spatial sin(p) vanishes on this periodic two-site spatial circle.
        # The two temporal spin orientations give D and D.T, each twice.
        dplus = sp.kronecker_product(sp.eye(n), b_spatial) - sp.kronecker_product(shift, sp.eye(2))
        blocks[color_sign] = dplus.inv(method="DM")
        single_pf[color_sign] = dplus.det(method="domain-ge")**2
    colors = ((1, 1, 1), (1, -1, -1))
    weights = [sp.prod(single_pf[sign] for sign in field) for field in colors]
    z = sum(weights)

    def average(readings):
        return sum(w * reading for w, reading in zip(weights, readings)) / z

    def first(profile, field):
        return sum(2*x*sp.trace(blocks[sign][:2, :2] * sp.diag(*profile)) for sign in field)

    def single_loop(profile, j, field):
        f = sp.diag(*profile)
        answer = sp.Integer(0)
        for sign in field:
            inv = blocks[sign]
            one = inv[:2, :2]
            forward, backward = inv[:2, 2*j:2*j+2], inv[2*j:2*j+2, :2]
            answer -= 2*x**2*sp.trace(backward*f*forward*f)
            if j == 0:
                answer += 2*x*sp.trace(one*f**2)
        return answer

    means = [first(prof, field) for field in colors]
    variance = average([reading**2 for reading in means]) - average(means)**2
    assert variance > 0
    # Differentiate the full finite polynomial for the two marked times.
    t, u = sp.symbols("t u")
    idx = (0, 1, 2*separation, 2*separation+1)
    update = sp.diag(*(x*y for y in (t*prof[0], t*prof[1], u*prof[0], u*prof[1])))
    pf_derivatives = {}
    for sign, inv in blocks.items():
        determinant = (sp.eye(4) + inv.extract(idx, idx)*update).det(method="domain-ge")
        coeff = sp.Poly(determinant, t, u)
        a = coeff.coeff_monomial(t)
        b = coeff.coeff_monomial(u)
        ab = coeff.coeff_monomial(t*u)
        pf_derivatives[sign] = (2*a, 2*b, 2*ab + 2*a*b)
    t_marks, u_marks, both = [], [], []
    for field in colors:
        terms = [pf_derivatives[sign] for sign in field]
        sum_t, sum_u = sum(row[0] for row in terms), sum(row[1] for row in terms)
        t_marks.append(sum_t)
        u_marks.append(sum_u)
        both.append(sum(row[2] for row in terms) + sum_t*sum_u - sum(row[0]*row[1] for row in terms))
    complete = average(both) - average(t_marks)*average(u_marks)
    assert complete == average([single_loop(prof, separation, field) for field in colors]) + variance

    window = [1, 2, 1] + [0]*(n-3)
    square_norm = sum(y*y for y in window)
    autocorr = [sp.Rational(sum(window[i]*window[(i+j) % n] for i in range(n)), square_norm) for j in range(n)]
    assert autocorr[0] == 1 and all(c >= 0 for c in autocorr) and autocorr[separation] == 0
    assert sum(c * variance for c in autocorr) == sp.Rational(sum(window)**2, square_norm)*variance

    loop_difference = sp.Integer(0)
    translation_difference = sp.Integer(0)
    for j, wj in enumerate(autocorr):
        plain = average([single_loop((1, 1), j, field) for field in colors])
        local = average([single_loop(prof, j, field) for field in colors])
        loop_difference += sp.Rational(s2, 2)*plain - wj*local
        for r in (0, 1):
            readings = [-sum(2*x**2 * blocks[sign][0, 2*j+r] * blocks[sign][2*j+r, 0] for sign in field)
                        for field in colors]
            spatial_overlap = sum(prof[y]*prof[(y+r) % 2] for y in (0, 1))
            translation_difference += average(readings)*(s2 - wj*spatial_overlap)
    assert loop_difference == translation_difference
    print("Two colored AP Wilson histories passed the full connected mixed derivative, smooth time subtraction, and spatial difference identity.")


def verify_weighted_inverse_commutator():
    # One genuine Wilson temporal spin orientation with AP seam and a
    # heterogeneous positive mass, for which the inverse is nonnormal.
    n = 4
    phase = sp.diag(1, sp.I, -1, -sp.I)
    shift = sp.Matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0]])
    d = sp.diag(*map(sp.Rational, ("3/2", "4/3", "5/4", "7/6"))) - shift
    assert d*d.H != d.H*d
    inv = d.inv()
    comm = phase*inv - inv*phase
    base_comm = phase*d - d*phase
    assert comm == -inv*base_comm*inv
    assert (base_comm.H*base_comm).applyfunc(sp.simplify) == 2*sp.eye(n)
    comm_sq = sp.trace(comm.H*comm)
    s4_fourth = sp.trace((inv.H*inv)**2)
    spatial_moment = sum(min((i-j) % n, (j-i) % n)**2 * inv[i, j]**2
                         for i in range(n) for j in range(n))
    assert sp.simplify(spatial_moment - comm_sq) <= 0
    assert sp.simplify(comm_sq - 2*s4_fourth) <= 0
    print("Nonnormal AP Wilson inverse passed the coordinate-phase commutator and weighted Hilbert–Schmidt bounds.")


if __name__ == "__main__":
    verify_hole_contact_and_radial_contraction()
    verify_folded_time_count()
    verify_three_spatial_axis_switches()
    verify_colored_wilson_loop_subtraction()
    verify_weighted_inverse_commutator()
