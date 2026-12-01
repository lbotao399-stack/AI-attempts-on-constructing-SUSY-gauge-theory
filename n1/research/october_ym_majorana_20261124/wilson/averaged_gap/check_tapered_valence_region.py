"""Exact checks for periodic Wilson tilts and the two-ended Dirichlet region."""

from fractions import Fraction
from math import ceil, isqrt

import numpy as np

from check_forward_spin_sources import inverse


def ceil_sqrt(number):
    root = isqrt(number)
    return root if root * root == number else root + 1


def pfaffian(matrix, prime):
    remaining = matrix % prime
    assert np.all((remaining+remaining.T) % prime == 0)
    value = 1
    while len(remaining):
        candidates = np.flatnonzero(remaining[0])
        if not len(candidates):
            return 0
        pivot = int(candidates[0])
        if pivot != 1:
            remaining[[1, pivot]] = remaining[[pivot, 1]]
            remaining[:, [1, pivot]] = remaining[:, [pivot, 1]]
            value = -value
        coefficient = int(remaining[0, 1])
        value = value*coefficient % prime
        first, second = remaining[:2, 2:]
        update = (np.outer(second, first)-np.outer(first, second)) % prime
        remaining = (remaining[2:, 2:]+pow(coefficient, -1, prime)*update) % prime
    return value


def rational_checks():
    # The independent constant-slope margin in (2) on a rational test pair.
    mass = Fraction(1, 2592)
    time_weight, space_weight = Fraction(3001, 3000), Fraction(10001, 10000)
    cosh_t, cosh_x = [(x + 1/x)/2 for x in (time_weight, space_weight)]
    sinh_t, sinh_x = [(x - 1/x)/2 for x in (time_weight, space_weight)]
    margin = mass + 2 - cosh_t - cosh_x - Fraction(1, 65536)
    assert margin > 0 and margin**2 > sinh_t**2 + sinh_x**2

    cases = 0
    for scale in (1, 3, 17, 57):
        for penalty in (2, 7, 10000):
            for cap in (Fraction(1, 3), Fraction(1, 11)):
                for distance in range(197):
                    root = ceil_sqrt(penalty * scale * (distance + 1))
                    slope = min(cap, Fraction(scale, root))
                    width = 1 + ceil(scale/cap) + 2*root
                    assert slope * (width-1) - penalty*slope**2*(distance+1) >= scale
                    cases += 1
    return cases


def check_compression(prime):
    # Two active axes of the Wilson operator. The other spatial transports
    # are identity. A real invariant spin doublet has these Clifford matrices.
    nt, nx = 7, 5
    spin = np.eye(2, dtype=np.int64)
    color = np.eye(3, dtype=np.int64)
    ident = np.eye(2*3*nt*nx, dtype=np.int64)
    local = ident[:6, :6]
    half = pow(2, -1, prime)
    mass = pow(2592, -1, prime)
    gamma = [np.diag([1, -1]), np.array([[0, 1], [1, 0]])]
    rotations = [color, np.roll(color, 1, axis=0), np.diag([1, -1, -1])]
    assert not np.array_equal(rotations[1] @ rotations[2], rotations[2] @ rotations[1])
    time_weight = 3001*pow(3000, -1, prime) % prime
    space_weight = 10001*pow(10000, -1, prime) % prime
    vertices = [(t, x) for t in range(nt) for x in range(nx)]

    def indices(t, x):
        start = 6*(t*nx+x)
        return np.arange(start, start+6)

    def neighbor(t, x, axis, direction):
        if axis == 0:
            return ((t+direction) % nt, x)
        return (t, (x+direction) % nx)

    def weight(t, x):
        return pow(time_weight, min(t, nt-t), prime) * pow(space_weight, min(x, nx-x), prime) % prime

    diagonal = np.repeat([weight(t, x) for t, x in vertices], 6)
    inverse_diagonal = np.array([pow(int(v), -1, prime) for v in diagonal])
    dirac = (2+mass)*ident
    edge_squares = np.zeros_like(dirac)
    residual = (2+mass)*ident
    for t, x in vertices:
        here = indices(t, x)
        for axis in (0, 1):
            next_t, next_x = neighbor(t, x, axis, 1)
            prev_t, prev_x = neighbor(t, x, axis, -1)
            there = indices(next_t, next_x)
            rot = rotations[(3*t+2*x+axis+t*x) % 3]
            if axis == 0 and t == nt-1:
                rot = -rot
            ratio = weight(next_t, next_x)*pow(weight(t, x), -1, prime) % prime
            previous = weight(t, x)*pow(weight(prev_t, prev_x), -1, prime) % prime
            inv_ratio = pow(ratio, -1, prime)
            inv_previous = pow(previous, -1, prime)
            mean_cosh = (ratio + previous + inv_ratio + inv_previous)*half**2 % prime
            mean_sinh = (ratio + previous - inv_ratio - inv_previous)*half**2 % prime
            residual[np.ix_(here, here)] -= mean_cosh*local + mean_sinh*np.kron(gamma[axis], color)
            for sign in (-1, 1):
                projector = half*(spin+sign*gamma[axis]) % prime
                transported = np.kron(projector, rot)
                if sign == -1:
                    dirac[np.ix_(here, there)] -= transported
                else:
                    dirac[np.ix_(there, here)] -= transported.T
                scale = (ratio if sign == 1 else inv_ratio)*half % prime
                difference = np.column_stack((np.kron(projector, color), -transported))
                both = np.concatenate((here, there))
                edge_squares[np.ix_(both, both)] += scale*((difference.T @ difference) % prime)
    dirac %= prime
    tilted = ((diagonal[:, None]*dirac) % prime)*inverse_diagonal[None, :] % prime
    assert np.array_equal(half*(tilted+tilted.T) % prime, (residual+edge_squares) % prime)

    # An irregular region crossing the spin seam; a temporal hop at its side
    # can depart even though the target time belongs to the retained interval.
    widths = {nt-1: 0, 0: 2, 1: 1, 2: 0}
    keep = np.concatenate([indices(t, x) for t, x in vertices
                           if t in widths and min(x, nx-x) <= widths[t]])
    outside = np.setdiff1d(np.arange(len(ident)), keep)
    cut = dirac[np.ix_(keep, keep)]
    cut_inverse = inverse(cut, prime)
    full = inverse(dirac, prime)
    error = (full[np.ix_(keep, keep)] - cut_inverse) % prime
    boundary = (-full[np.ix_(keep, outside)] @ dirac[np.ix_(outside, keep)]) % prime
    assert np.any(error) and np.array_equal(error, (boundary @ cut_inverse) % prime)
    assert np.array_equal((residual+edge_squares)[np.ix_(keep, keep)] % prime,
                          (half*(tilted[np.ix_(keep, keep)]+tilted[np.ix_(keep, keep)].T)) % prime)

    # A tangent to a genuine adjoint-link rotation. The perturbation has
    # rank at most four, so the Pfaffian along its linear tangent is at most
    # quadratic. Its derivative at zero is the exact symmetric difference.
    t, x, axis = 0, 0, 1
    here, there = indices(t, x), indices(*neighbor(t, x, axis, 1))
    rot = rotations[(3*t+2*x+axis+t*x) % 3]
    generator = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
    direction = np.zeros_like(dirac)
    direction[np.ix_(here, there)] = -np.kron(half*(spin-gamma[axis]) % prime, generator @ rot)
    direction[np.ix_(there, here)] = -np.kron(half*(spin+gamma[axis]) % prime, generator @ rot).T
    cut_direction = direction[np.ix_(keep, keep)]
    charge = np.kron(np.eye(nt*nx, dtype=np.int64), np.kron(np.array([[0, 1], [-1, 0]]), color))

    def log_pf_derivative(d, change, site_charge):
        skew = (site_charge @ d) % prime
        skew_change = (site_charge @ change) % prime
        central = pfaffian(skew, prime)
        plus = pfaffian(skew + skew_change, prime)
        minus = pfaffian(skew - skew_change, prime)
        return (plus-minus)*pow(2*central % prime, -1, prime) % prime

    full_score = log_pf_derivative(dirac, direction, charge)
    cut_score = log_pf_derivative(cut, cut_direction, charge[np.ix_(keep, keep)])
    assert full_score == half*int(np.trace(full @ direction)) % prime
    assert cut_score == half*int(np.trace(cut_inverse @ cut_direction)) % prime
    assert (full_score-cut_score) % prime == half*int(np.trace(error @ cut_direction)) % prime
    assert full_score != cut_score
    return len(ident), len(keep)


if __name__ == "__main__":
    print(f"{rational_checks()} exact profile bounds and a rational positive Clifford margin")
    for prime in (65521, 65537):
        full, cut = check_compression(prime)
        print(f"prime {prime}: full {full}, Dirichlet {cut}, weighted squares, boundary identity and Pfaffian scores")
