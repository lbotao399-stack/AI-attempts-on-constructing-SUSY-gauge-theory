"""Replay the local SU(2) comparisons and the temporal plaquette source formulas."""
from itertools import product

import numpy as np
import mpmath as mp


def coupled(left, right):
    return set(range(abs(left - right), left + right + 1, 2))


def representation_comparisons():
    for edge, other, increment in product(range(10), range(10), range(12)):
        assert coupled(edge, other) <= coupled(edge + increment, other + increment)
        assert edge in coupled(edge + increment, increment)
    # Three large intra-tile legs survive toggling the source bond parity.
    # The distinguished leg can be inside the tile or connect two tiles.
    examples = 0
    for internal in (False, True):
        for original in product(range(3), repeat=4):
            for doubled_charge in range(1, 8):
                for exterior in range(0, 5):
                    if (sum(original) + doubled_charge + exterior) % 2:
                        continue
                    height = 6
                    parities = [a % 2 for a in original]
                    parities[0] ^= doubled_charge % 2
                    labels = [(height if internal or i else 0) + p
                              for i, p in enumerate(parities)]
                    legs = labels + [exterior]
                    assert sum(legs) % 2 == 0 and 2 * max(legs) <= sum(legs)
                    examples += 1
    print(f"Square and static Clebsch–Gordan inclusions, {examples} charged parity repairs")


def neighborhood():
    def neighbors(vertex, n):
        return {tuple((x + shift) % n if i == axis else x
                      for i, x in enumerate(vertex))
                for axis in range(3) for shift in (-1, 1)}

    def bond(v, w):
        return tuple(sorted((v, w)))

    for n in (8, 9, 10, 13):
        for x, y in [((0, 0, 0), (n-1, 0, 0)), ((0, 1, 2), (0, 2, 2))]:
            ends = {x, y}
            first = {bond(v, w) for v in ends for w in neighbors(v, n) - ends}
            outer = {w for e in first for w in e if w not in ends}
            assert len(first) == len(outer) == 10
            further = [bond(v, w) for v in outer for w in neighbors(v, n) - ends]
            assert len(further) == 50 and all(e not in first for e in further)
            assert max(further.count(e) for e in set(further)) == 2
            shift = next(i for i in range(3) if x[i] == y[i])
            def shifted(v):
                return tuple((a+1) % n if i == shift else a for i, a in enumerate(v))
            square = {bond(x,y), bond(x,shifted(x)), bond(y,shifted(y)),
                      bond(shifted(x),shifted(y))}
            local = {bond(x,y)} | first | set(further)
            assert len(square) == len(square & local) == 4
    print("Four-link energy certificate on straight and wrapping bonds, four periods")


def plaquette():
    points, weights = np.polynomial.legendre.leggauss(120)
    theta = (np.pi / 2) * (points + 1)
    x = np.cos(theta)
    def radial(coupling, label, power):
        terms = (np.sin(theta) * np.sin((label+1)*theta) / (label+1)
                 * np.exp(coupling * (x-1)) * x**power)
        return np.dot(weights, terms)

    def wilson(coupling, label):
        return float(2 * mp.exp(-coupling) * mp.besseli(label+1, coupling) / coupling)

    for beta, label in product((4., 9., 17.), (0, 1, 3, 5, 7)):
        values = [radial(beta, label, k) / wilson(beta, label) for k in range(4)]
        slope = label / beta + wilson(beta, label+1) / wilson(beta, label)
        casimir = label*(label+2)
        assert np.allclose(values[:3], [1, slope, 1+casimir/beta**2-3*slope/beta],
                           atol=1e-9, rtol=1e-9)
        # Fundamental character fusion gives all polynomial multipliers.
        coeff = np.array([wilson(beta,k) for k in range(label+4)])
        for n in range(1, 4):
            j = np.arange(len(coeff)-1)
            lower = np.r_[0., coeff[:-2]]
            coeff = ((j+2)*coeff[1:] + j*lower)/(2*(j+1))
            assert abs(coeff[label]/wilson(beta, label) - values[n]) < 1e-9
    print("Haar plaquette integrals, angular Casimir contact and three character products")


def mixed_trace():
    rng = np.random.default_rng(10331)
    def power(a, t):
        val, vec = np.linalg.eigh(a)
        return (vec * val**t) @ vec.T
    def norm(a, p):
        return np.linalg.norm(np.linalg.svd(a, compute_uv=False), ord=p)

    for period in (5, 12):
        x = rng.normal(size=(7,7))
        kinetic = np.diag(np.linspace(.2,.9,7))
        spatial = x @ x.T + np.eye(7)
        g = power(spatial,.5) @ power(kinetic,.5)
        transfer = g.T @ g
        # Evaluate fractional thermal powers in the transfer eigenbasis.
        eig, basis = np.linalg.eigh(transfer)
        w = eig**period / sum(eig**period)
        def thermal(t):
            return (basis * w**t) @ basis.T
        signed = np.diag(rng.normal(size=7))
        abs_mark = np.abs(signed)
        first = np.trace(thermal(1) @ abs_mark)
        second = np.trace(thermal(1) @ signed @ signed)
        for s in (0., .1, .25, .5, .75, 1.):
            t = min(s, 1-s)
            bound = first**(2*t) * second**(.5-t)
            assert norm(thermal(s)@signed@thermal(1-s), 1) <= bound + 5e-10
        projections = np.eye(7)[[0,3,5]]
        for q in projections:
            p = np.diag(q)
            assert np.allclose(norm(g@p@g.T,period), norm(p@transfer@p,period))
    print("Two half steps, unnormalized repeated marks and mixed thermal interpolation")


def square_transfer():
    # Spatial cycle with four bonds, no matter. Gauss singlets reduce to
    # the orthonormal SU(2) characters of the single square holonomy.
    points, weights = np.polynomial.legendre.leggauss(120)
    angle = (np.pi / 2) * (points + 1)
    for beta in (4., 11.):
        coeff = [float(2 * mp.exp(-beta) * mp.besseli(j+1, beta) / beta)
                 for j in range(17)]
        for j in range(9):
            diagonal = sum((k+1)*coeff[k] for k in range(0,2*j+1,2))
            radial = np.dot(weights, np.sin((j+1)*angle)**2
                             * np.exp(beta*(np.cos(angle)-1)))
            assert np.isclose(diagonal, radial, rtol=2e-12, atol=2e-14)
            assert coeff[j]**4 * diagonal > 0
    # The class harmonic of a square has only doubled labels l and l-2
    # on one of its edges. Use angular orthogonality with independent powers.
    nodes = (np.arange(180) + .5) * np.pi / 180
    for left, right, degree in product(range(4), range(4), range(5)):
        factors = (2 * np.sin((left+1)*nodes) * np.sin((right+1)*nodes)
                   * np.cos(nodes)**degree)
        threshold = left + right + degree + 2
        for label in (threshold+1, threshold+2, threshold+7):
            assert abs(np.mean(factors*np.cos(label*nodes))) < 2e-13
    print("Four-bond Wilson square: 18 fusion diagonals and 240 forbidden angular blocks against radial Haar")


def rectangular_time_zero():
    rng = np.random.default_rng(10344)
    def positive_root(a):
        eig, vec = np.linalg.eigh(a)
        return (vec * np.sqrt(eig)) @ vec.T
    def schatten(a, order):
        return np.linalg.norm(np.linalg.svd(a, compute_uv=False), ord=order)
    for nl, nr in ((4,7), (6,3), (5,5)):
        left = rng.normal(size=(nl,nl))
        right = rng.normal(size=(nr,nr))
        b = positive_root(left.T@left + np.eye(nl))
        c = positive_root(right.T@right + np.eye(nr))
        k = np.diag(np.linspace(.12,.73,nl))
        h = np.diag(np.linspace(.09,.89,nr))
        gl = b@k
        gr = c@h
        tau = np.linalg.norm(gl,2)**2
        vl = gl@gl.T/tau
        vr = gr@gr.T/tau
        d = rng.normal(size=(nl,nr))
        insertion = b @ d @ np.linalg.inv(c)
        weighted = np.linalg.solve(k, d@h) @ gr.T / np.sqrt(tau)
        factor = np.linalg.solve(positive_root(vl), gl) / np.sqrt(tau)
        assert np.allclose(factor.T@factor, np.eye(nl))
        assert np.allclose(insertion@vr, positive_root(vl)@factor@weighted)
        el, vec = np.linalg.eigh(vl)
        for t in (.01, .1, .5):
            low = vec[:,el<=t] @ vec[:,el<=t].T
            assert np.linalg.norm(low@insertion@vr,2) <= np.sqrt(t)*np.linalg.norm(weighted,2)+1e-11
        pl = np.diag(np.arange(nl)%2 == 0)
        pr = np.diag(np.arange(nr)%2 == 0)
        sl, sr = positive_root(vl), positive_root(vr)
        mark = sl @ d @ sr
        for order in (3, 7, np.inf):
            cost = np.linalg.norm(d,2) * (
                schatten((np.eye(nl)-pl)@sl,2*order) * schatten(sr,2*order)
                + schatten(sl,2*order) * schatten(sr@(np.eye(nr)-pr),2*order))
            assert schatten(mark-pl@mark@pr,order) <= cost+1e-10
    print("Charged rectangular Ward compression and the physical inverse-half-transfer factorization")


def wilson_composite_translation():
    # U_1(n) has diagonal entries i^angle and its conjugate, U_2=1.
    # Positive 12-plaquettes therefore have exponent angle(n)-angle(n+e_2).
    traces = (1, 0, -1, 0)
    for angles, expected in [((0,1,2,3), (3,3,3,3)), ((0,0,1,0), (0,3,1,0))]:
        leaves = tuple((a-angles[(i+1)%4])%4 for i,a in enumerate(angles))
        assert leaves == expected
    values = tuple(traces[j] for j in leaves)
    assert values == (1,0,0,1) and values[1]-values[-1] == -1
    # The continuous derivative of the fundamental half-trace at I vanishes
    # on all three tangent matrices. The discrete difference above is -1/2.
    for tangent in (np.array([[0,1j],[1j,0]]), np.array([[0,1],[-1,0]]),
                    np.diag([1j,-1j])):
        assert np.trace(tangent) == 0
    print("Exact period-four composite translation obstruction and uniform Cartan leaves")


def square_ghost_corners():
    from sympy import I, Matrix, Rational, eye, zeros, trace
    pauli = (Matrix([[0,1],[1,0]]), Matrix([[0,-I],[I,0]]), Matrix([[1,0],[0,-1]]))
    generators = tuple(-I * v / 2 for v in pauli)
    stored = [(eye(2) - I*sum((a*v for a,v in zip(row,pauli)),zeros(2)))/3
              for row in ((2,2,0),(0,2,-2),(2,0,2),(-2,2,0))]
    signs = (1,1,-1,-1)
    traversed = [u if s == 1 else u.H for u,s in zip(stored,signs)]
    def multiply(edges):
        result = eye(2)
        for edge in edges:
            result *= edge
        return result.applyfunc(lambda z: z.expand())
    assert all(multiply([u,u.H]) == eye(2) for u in stored)
    for corner in range(4):
        w = multiply(traversed[corner:]+traversed[:corner])
        x = trace(w)/2
        q = [-trace(t*w) for t in generators]
        assert (sum(y**2 for y in q)+x**2).expand() == 1
        for edge in ((corner-1)%4, corner):
            at_stored_start = (edge == corner) == (signs[edge] == 1)
            u = stored[edge]
            for m,t in enumerate(generators):
                du = t*u if at_stored_start else u*t
                ordered = traversed.copy()
                ordered[edge] = du if signs[edge] == 1 else -u.H*du*u.H
                assert (trace(multiply(ordered))/2 + signs[edge]*q[m]/2).expand() == 0
        c1, c2 = signs[(corner-1)%4], signs[corner]
        spin = c1*pauli[0]+c2*pauli[1]
        assert (spin.H*spin).expand() == 2*eye(2)
        assert sum(y**2 for y in q).expand() * Rational(1,8) == (1-x*x).expand()/8
    print("Exact noncommuting Wilson square: 24 endpoint derivatives and four ghost row norms")


if __name__ == "__main__":
    representation_comparisons()
    neighborhood()
    plaquette()
    mixed_trace()
    square_transfer()
    rectangular_time_zero()
    wilson_composite_translation()
    square_ghost_corners()
