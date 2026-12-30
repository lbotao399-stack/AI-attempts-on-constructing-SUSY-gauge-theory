#!/usr/bin/env python3
"""Independent exact examples for the regulator, sources and one block step.

Run python3 -I -B paper/check_finite.py.  These tests check signs, factors and
constants.  They do not check an estimate uniformly in the lattice size.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod

import sympy as sp


def check_constants():
    assert 1 - 30 * Q(8, 1000) == Q(19, 25)
    assert 1 - 30 * Q(1, 60) == Q(1, 2)
    assert Q(13, 32) / (1 - Q(511, 512)) == 208
    q = 1 - Q(19, 25)/256
    assert q == Q(6381, 6400)
    assert Q(13, 32)/(1-q) == Q(2600, 19)
    assert 2*Q(13, 32)/(1-q) == Q(5200, 19)
    k = 2**18
    # Bernoulli gives (512/511)^512 > 2. Use exp(1) < 3.
    assert 1 + Q(512, 511) > 2 and k == 512 * 512
    assert 3 * (2 * (8*k+1)**4 + (8*k+1)**8) < 2**(512-332)
    # Incident ordered simplices on the smallest cover. Every vertex
    # position is distinct for a given permutation of the four axes.
    incident = set()
    for perm in permutations(range(4)):
        for pos in range(5):
            base = tuple(-int(i in perm[:pos]) % 3 for i in range(4))
            corners = tuple(tuple((base[i]+int(i in perm[:r])) % 3 for i in range(4))
                            for r in range(5))
            assert corners[pos] == (0,)*4 and len(set(corners)) == 5
            incident.add(corners)
    assert len(incident) == 5*factorial(4) == 120
    assert 5*(len(incident)-1) == 595 < 599
    t = Q(5, 64)**2
    assert 5*(3*t**2-2*t**3) < 5*3*t**2 == Q(9375, 64**4)
    assert 9375*600**600 < 599**599*64**4
    B = 384
    doublet = 4*Q(1, 2**30)
    lower = Q(1, 64)-comb(4, 2)*B**2*doublet
    change = Q(2, B)+3*B*doublet
    assert lower == Q(101, 8192) and change == Q(32795, 6291456)
    assert change/lower == Q(32795, 77568) < Q(3, 7)
    assert (4*Q(3, 7)/2)**2 < 1-30*2*doublet
    assert sp.Matrix([[1, 2], [2, 1]]).det() == -3


def check_color_and_plaquette():
    colors = list(sp.symbols("x:4"))
    colors.append(-sum(colors))
    pair = [x+y for x, y in combinations(colors, 2)]
    for degree, factor in [(2, 3), (3, 1)]:
        assert sp.expand(sum(x**degree for x in pair) - factor*sum(x**degree for x in colors)) == 0
    assert sp.expand(sum((x-y)**2 for x, y in product(colors, repeat=2))
                     - 10*sum(x**2 for x in colors)) == 0

    # Traceless projection, keeping the trace moments algebraically independent.
    t, x = sp.symbols("t x")
    moments = [sp.Integer(5), sp.Integer(0), *sp.symbols("p2:7")]

    def trace(poly):
        return sum(c*t**j*moments[i] for (j, i), c in sp.Poly(poly, t, x).terms() if j <= 6)

    odd = t*x + (t*x)**3/6 + (t*x)**5/120
    curvature = odd - trace(odd)/5
    w = 1 - trace(sum((t*x)**j/factorial(j) for j in range(0, 7, 2)))/5
    diff = w + trace(curvature**2)/10 - trace(curvature**4)/40
    assert sp.expand(diff - t**6 * (-moments[6]/80 + moments[3]**2/360)) == 0


def check_pairing():
    # An exact complex change of basis. Omitting the overline in (116.9) must fail.
    eye = sp.eye(5)
    pairs = list(combinations(range(5), 2))

    def pairing(u, conjugate):
        w = sp.Matrix([[u[i]*eye[j, k] - u[j]*eye[i, k] for k in range(5)] for i, j in pairs])
        b = sp.zeros(10)
        for i, p in enumerate(pairs):
            for j, q in enumerate(pairs):
                if len(set(p+q)) == 4:
                    m, = set(range(5)).difference(p+q)
                    b[i, j] = parity(p+q+(m,))*u[m]
        if conjugate:
            b = b.conjugate()
        return b.row_join(w).col_join(w.T.row_join(-u.conjugate()*u.conjugate().T))

    g = sp.diag(sp.I, -sp.I, 1, 1, 1)
    g[:2, :2] = g[:2, :2] * sp.Matrix([[3, -4], [4, 3]]) / 5
    assert g.det() == 1 and g.H*g == eye
    wedge = sp.Matrix([[g.extract(p, q).det() for q in pairs] for p in pairs])
    rho = sp.diag(wedge, g.conjugate())
    for conjugate in (False, True):
        base = pairing(eye[:, 0], conjugate)
        moved = pairing(g[:, 0], conjugate)
        assert (moved == rho*base*rho.T) == conjugate
    assert moved.T == moved and moved.H*moved == sp.eye(15) and moved.det() == 1


def check_spin_and_index():
    spin = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    spin = [-sp.I*s for s in spin] + [sp.eye(2)]
    gamma = [sp.zeros(2).row_join(s).col_join(s.H.row_join(sp.zeros(2))) for s in spin]
    five = prod(gamma, start=sp.eye(4))
    j = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(j, -j)
    real = sp.diag(j, j)
    assert five == sp.diag(1, 1, -1, -1) and C.T == -C and C*C == -sp.eye(4)
    for i, a in enumerate(gamma):
        assert a == a.H and a.T*C == -C*a and a*real == real*a.conjugate()
        for k, b in enumerate(gamma):
            assert a*b + b*a == int(i == k)*2*sp.eye(4)
    assert sum(2*sum(corner)-1 < 0 for corner in product((0, 1), repeat=4)) == 1

    def quaternion(z, w):
        return sp.Matrix([[z, -sp.conjugate(w)], [w, sp.conjugate(z)]])

    def clutch(u, v):
        return (sp.kronecker_product(v.T, sp.eye(2)).row_join(sp.kronecker_product(sp.eye(2), u))
                .col_join((-sp.kronecker_product(sp.eye(2), u.H))
                          .row_join(sp.kronecker_product(v.conjugate(), sp.eye(2)))))

    g = quaternion(3*sp.I, 4)/5
    p, q = quaternion(1, sp.I)/2, quaternion(sp.I, -1)/2
    left = sp.diag(sp.kronecker_product(g.conjugate(), g), sp.eye(4))
    right = sp.diag(sp.kronecker_product(sp.eye(2), g), sp.kronecker_product(g.conjugate(), sp.eye(2)))
    assert clutch(p, q).H * clutch(p, q) == sp.eye(8)
    assert clutch(g*p, g*q) * left == right * clutch(p, q)

    # Two independent transports. Vectorize matrices by columns.
    h = quaternion(4, 3*sp.I)/5
    assert g*h != h*g and h.H*h == sp.eye(2)
    mixed = sp.kronecker_product(h.conjugate(), g)
    opposite = sp.kronecker_product(g.conjugate(), h)
    left = sp.diag(sp.kronecker_product(g.conjugate(), g), sp.kronecker_product(h.conjugate(), h))
    right = sp.diag(mixed, opposite)
    assert clutch(g*p*h.H, g*q*h.H) * left == right * clutch(p, q)
    adjugate = sp.Matrix([[0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0], [1, 0, 0, 0]])
    assert adjugate*opposite == mixed*adjugate
    assert real*real.conjugate() == -sp.eye(4)


def check_twist():
    # One twisted plane. The central commutator disappears in the mixed action.
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    a, b = (sp.I*x for x in pauli[:2])
    center = a*b*a.H*b.H
    assert center == -sp.eye(2) and sp.kronecker_product(center.conjugate(), center) == sp.eye(4)
    # Fold noncommuting links onto the base torus. A seam conjugates
    # the next link, even when every step crosses a seam (N = 1).
    omega = (a, b, sp.eye(2), sp.eye(2))
    turns = tuple((3*sp.eye(2)+4*sp.I*p)/5 for p in pauli)
    for N in (1, 2):
        def hop(x, i):
            return tuple((y+(k == i)) % N for k, y in enumerate(x))

        def link(x, i):
            return turns[(i+sum((k+1)*y for k, y in enumerate(x))) % 3]

        def seam(x, i):
            return omega[i] if x[i] == N-1 else sp.eye(2)

        checks = 0
        for x, (i, j) in product(product(range(N), repeat=4), permutations(range(4), 2)):
            u, v = link(x, i), link(x, j)
            w, z = link(hop(x, i), j), link(hop(x, j), i)
            h, k = seam(x, i), seam(x, j)
            ref = h*k*h.H*k.H
            assert ref == (-1 if {i, j} == {0, 1} and x[i] == x[j] == N-1 else 1)*sp.eye(2)
            lifted = u*(h*w*h.H)*(k*z.H*k.H)*v.H
            folded = (u*h)*(w*k)*(z*h).H*(v*k).H
            assert (folded-lifted*ref).expand() == sp.zeros(2)
            checks += 1
        assert checks == 12*N**4
    shifts = []
    for x in pauli:
        signs = [(m*x*m.H*x).trace()/2 for m in [a, b]]
        assert all(s in [-1, 1] for s in signs)
        shifts.append(signs.count(-1))
    assert shifts == [1, 1, 2]

    # Side two: shifted momenta are ±pi/2, unshifted ones are zero or pi.
    # Enclose each square root by adjacent rationals, then bound the full ratio.
    def factor(m, lower):
        count = 0
        scale = 10**9
        value = Q(1)
        for k in range(5-m):
            w = m + 2*k - 1
            n = (w*w + m)*scale**2
            r = isqrt(n)
            assert r*r <= n < (r+1)**2 and w >= 0
            u = (1+Q(w*scale, r+int(lower)))/2
            multiplicity = 2**m * comb(4-m, k)
            value *= u**multiplicity
            count += multiplicity
        assert count == 16
        return value

    def ratio(lower):
        return prod(factor(m, lower) for m in shifts) / factor(4, not lower)**3

    assert Q(4325, 10000) < ratio(True) <= ratio(False) < Q(4326, 10000)


def parity(order):
    return (-1)**sum(x > y for x, y in combinations(order, 2))


# A bit mask records an increasing word. Multiplication counts the transpositions
# needed to restore order. The scalar and zero polynomial use masks 0 and {}.
def multiply(a, b):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            if not u & v:
                swaps = sum((u >> (j+1)).bit_count() for j in range(v.bit_length()) if v >> j & 1)
                out[u | v] = out.get(u | v, 0) + (-1)**swaps*x*y
    return {k: sp.expand(c) for k, c in out.items() if sp.expand(c) != 0}


def exponential(matrix):
    # Multiply elementary factors instead of taking a power or calling a Pfaffian library.
    result = {0: 1}
    for i, j in combinations(range(matrix.rows), 2):
        coeff = (matrix[i, j] - matrix[j, i])/2
        if coeff:
            result = multiply(result, {0: 1, (1 << i) | (1 << j): coeff})
    return result


def raw(matrix, order):
    return sum(parity(p) * prod(matrix[order[p[i]], order[p[i+1]]] for i in range(0, len(p), 2))
               for p in permutations(range(len(order))))


def with_sources(matrix, n):
    # Physical slots first, external slots last. The exponent is eta^T lambda.
    physical = matrix.rows
    full = sp.diag(matrix, sp.zeros(n))
    full[:n, physical:] = -sp.eye(n)
    full[physical:, :n] = sp.eye(n)
    mask = (1 << physical)-1
    return {k >> physical: c for k, c in exponential(full).items() if k & mask == mask}


def check_sources():
    j = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(j, -j)
    assert exponential(C)[15] == -1
    assert raw(C, [0, 1, 3, 2]) == 8
    m = sp.zeros(4)
    for (i, k), value in zip(combinations(range(4), 2), sp.symbols("m:6")):
        m[i, k], m[k, i] = value, -value
    for matrix in [sp.zeros(4), sp.diag(j, sp.zeros(2)), C, m, m+sp.ones(4)]:
        gaussian = exponential(matrix)
        for order in permutations(range(4)):
            assert sp.expand(raw(matrix, order) - parity(order)*8*gaussian.get(15, 0)) == 0
        for length in range(5):
            for inserted in permutations(range(4), length):
                word = {0: 1}
                for i in inserted:
                    word = multiply(word, {1 << i: 1})
                keep = [i for i in range(4) if i not in inserted]
                minor = raw(matrix, keep) if len(keep) % 2 == 0 else sp.Integer(0)
                k = len(keep)//2
                expected = parity(tuple(keep)+inserted)*sp.sympify(minor)/(2**k*factorial(k))
                assert sp.expand(multiply(gaussian, word).get(15, 0) - expected) == 0
        repeated = multiply({1: 1}, {1: 1})
        assert multiply(gaussian, repeated) == {}
        doubled = (-C).row_join(C).col_join(C.row_join(matrix-C))
        original = with_sources(matrix, 4)
        contact = multiply(exponential(C), original)
        assert with_sources(doubled, 4) == multiply({0: exponential(-C)[15]}, contact)
        assert multiply(exponential(-C), contact) == original
    # An index-two example checks the sign of the selection rule away from the index-four domain.
    for upper, lower in product((0, 1), repeat=2):
        D = sp.diag(upper, upper, lower, lower)
        index = 2*(lower-upper)
        corrected = multiply(exponential(C), with_sources(C*D, 4))
        assert corrected
        for mask in corrected:
            assert (mask & 3).bit_count() - (mask >> 2).bit_count() == index


def check_bilinears():
    # One chirality, all three colors. Independent auxiliary generators are
    # ordered first. Test the top coefficient before integrating the gluino.
    def add(*terms):
        result = {}
        for term in terms:
            for k, v in term.items():
                result[k] = result.get(k, 0) + v
        return {k: v for k, v in result.items() if v}

    def scale(c, poly):
        return {k: c*v for k, v in poly.items() if c*v}

    def power(poly, n):
        result = {0: 1}
        for _ in range(n):
            result = multiply(result, poly)
        return result

    for c in (1, -1):
        block = sp.Matrix([[0, c], [-c, 0]])
        C = sp.diag(block, block, block)
        weight = exponential(-C)
        physical = exponential(C)
        doublet = [{1 << i: 1, 1 << (6+i): 1} for i in range(6)]
        sigma = add(*(scale(2*c, multiply(doublet[i], doublet[i+1])) for i in range(0, 6, 2)))
        B = {3 << i: 2*c for i in range(0, 6, 2)}
        shifted = add(B, {0: -6})

        def average(poly):
            return {k >> 6: v/weight[63] for k, v in multiply(weight, poly).items() if k & 63 == 63}

        def mean(poly):
            return multiply(physical, poly).get(63, 0)/physical[63]

        assert average(sigma) == shifted
        assert average(power(sigma, 2)) == add(power(shifted, 2), scale(4, B), {0: -12})
        assert average(power(sigma, 3)) == add(power(B, 3), scale(-6, power(B, 2)),
                                               scale(24, B), {0: -48})
        assert [mean(power(B, j)) for j in (1, 2, 3)] == [6, 24, 48]
        assert mean(average(power(sigma, 3))) == 0 and mean(power(shifted, 3)) == 48
        # Insert either spin component from a second site. Order the two
        # new auxiliary generators after the six old ones, before all gluinos.
        sigma8 = {(k & 63) | ((k >> 6) << 8): v for k, v in sigma.items()}
        w8 = exponential(sp.diag(-C, -block))
        for i in (0, 1):
            other = {1 << (6+i): 1, 1 << (14+i): 1}
            actual = multiply(w8, multiply(other, sigma8))
            assert {k >> 8: v/w8[255] for k, v in actual.items() if k & 255 == 255} == \
                multiply({1 << (6+i): 1}, shifted)


def check_four_point():
    # Tensor entries of gamma^3 C, retaining all Wick signs. Sum each color
    # independently before comparing with the three Wick products of X.
    j = sp.Matrix([[0, 1], [-1, 0]])
    gamma3 = sp.zeros(2).row_join(sp.eye(2)).col_join(sp.eye(2).row_join(sp.zeros(2)))
    numerator = gamma3*sp.diag(j, -j)
    assert numerator[0, 3] == numerator[3, 0] == -1
    times, spins = (3, 2, 1, 0), (0, 3, 0, 3)
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    def sign(pairing):
        return parity(pairing[0]+pairing[1])

    def gauge(i, j):
        return Q(1, (times[i]-times[j])**4)

    def difference(rows):
        def spin(i, j):
            return Q(-int((rows[i].T*numerator*rows[j])[0]), (times[i]-times[j])**3)

        four = 0
        for colors in product(range(3), repeat=4):
            def pair(fn, pairing):
                return prod(fn(i, j) if colors[i] == colors[j] else 0 for i, j in pairing)
            four += sum(pair(gauge, p) for p in pairs) * sum(sign(p)*pair(spin, p) for p in pairs)
        wick = sum(sign(p)*prod(3*gauge(i, j)*spin(i, j) for i, j in p) for p in pairs)
        return four - wick

    basis = sp.eye(4)
    assert difference([basis.col(i) for i in spins]) == Q(277, 1728)
    # For the article's single row the unit-separation spin reading is twice as large.
    mixed = basis.col(0) + basis.col(3)
    assert -(mixed.T*numerator*mixed)[0] == 2
    assert difference([mixed]*4) == 2**2 * Q(65, 576)


def check_cell_paths():
    # Each signed step is +/- (axis+1). Reduce the comparison words inside
    # the patch, checking every intermediate vertex, including the end caps.
    cell = list(product((-1, 0, 1), repeat=4))
    tree = lambda r: [i*x for i, x in enumerate(r, 1) if x]
    back = lambda w: [-i for i in reversed(w)]
    for i in range(1, 5):
        def traverse(word):
            pos, crossings = [0]*4, []
            for step in word:
                j = abs(step)-1
                if step == i and pos[j] == 1:
                    crossings.append(tuple(pos))
                pos[j] += 1 if step > 0 else -1
                assert -1 <= pos[j] <= (4 if j == i-1 else 1)
            return tuple(pos), crossings

        def slide(word, start, count, width):
            # Move the width consecutive i steps to the left across count letters.
            swaps = 0
            for p in range(start-1, start-count-1, -1):
                for j in range(p, p+width):
                    assert word[j+1] == i and abs(word[j]) != i
                    word[j], word[j+1] = word[j+1], word[j]
                    traverse(word)
                    swaps += 1
            return swaps

        def reduce_crossing(prefix, middle, suffix):
            word = prefix + middle + suffix
            end, bonds = traverse(word)
            assert end == tuple(3*int(j == i) for j in range(1, 5)) and len(bonds) == 1
            u = [x for x in prefix if abs(x) < i]
            v = [x for x in prefix if abs(x) > i]
            swaps = slide(word, len(prefix), len(v), len(middle))
            pos = len(prefix) + len(middle) - len(v)
            assert word[pos:pos+2*len(v)] == v + back(v)
            del word[pos:pos+2*len(v)]
            mid = word[len(u):len(word)-len(u)]
            assert all(abs(x) == i for x in mid) and sum(mid) == 3*i
            word = u + [i]*3 + back(u)
            swaps += slide(word, len(u), len(u), 3)
            assert swaps <= 9 and word == [i]*3 + u + back(u)
            return bonds[0]

        counts = {}
        for r in cell:
            w = tree(r)
            bond = reduce_crossing(w, [i]*3, back(w))
            counts[bond] = counts.get(bond, 0)+1
            if r[i-1] == 1:
                other = list(r)
                other[i-1] = -1
                assert reduce_crossing(w, [i], back(tree(other))) == r
            else:
                other = list(r)
                other[i-1] += 1
                word = w+[i]
                n = sum(abs(x) > i for x in w)
                assert slide(word, len(w), n, 1) <= 3
                if -i in word:
                    k = word.index(-i)
                    assert word[k+1] == i
                    del word[k:k+2]
                assert word == tree(other)
        assert len(counts) == 27 and set(counts.values()) == {3}

    # Each axis may have a minus sign on either internal edge, or neither.
    sums = [sum(prod(1 if x == 0 or x != c else -1 for x, c in zip(r, seam))
                for r in cell) for seam in cell]
    assert min(sums) == 1 and max(sums) == 81
    cap = Q(1, 2**30)
    eps = 8*cap
    assert 0 < 1-Q(31, 2)*eps and (1-Q(31, 2)*eps)**2 <= 1-30*eps
    assert 25*81*Q(25, 24)*81 == Q(1366875, 8) < 180000
    assert 25+(Q(25, 24)*81)**2 == Q(457225, 64) < 7200
    assert 7200*4*81 == 2332800 and 180000 < 2332800*80
    assert 2332800*(Q(124, 3)*eps+80*cap) == Q(467775, 524288) < 1

    # The smallest fine gauge torus has two coarse cells per axis.
    # Count the straight steps of all paths, retaining repeated edges.
    for i in range(4):
        shifts = [dict() for _ in range(3)]
        for y, d in product(product(range(2), repeat=4), cell):
            for r in range(3):
                x = tuple((3*y[k]+d[k]+r*(i == k)) % 6 for k in range(4))
                shifts[r][x] = shifts[r].get(x, 0)+1
        assert all(len(s) == 6**4 and set(s.values()) == {1} for s in shifts)
    assert 18**2*648 == 209952 and 648 < 26**2
    assert 2*(9*11**2 + 18*11 + 9*11) <= 3000 and 3000*cap < Q(1, 2)
    assert 18*150 + 3000 <= 6000
    assert 26*18 < 512*(1-26*6000*cap)
    assert 2*2*3*Q(3, 81) == Q(4, 9)
    assert 24+6*27*Q(4, 9) == 96
    assert Q(1, 512**2)-96*cap > Q(1, 2**19)
    assert 24+96*cap < 25


def check_nonnormal():
    # A two-site algebra test. The seam shift squares to -1. The average
    # has one output row per spin, so Q Q^T is 1/2, not the identity.
    T = sp.Matrix([[0, 1], [-1, 0]])
    C0 = sp.diag(T, -T)
    C = sp.diag(C0, C0)
    G = sp.diag(1, 1, -1, -1, 1, 1, -1, -1)
    gamma = sp.zeros(2).row_join(sp.eye(2)).col_join(sp.eye(2).row_join(sp.zeros(2)))
    D = (sp.eye(8) + sp.kronecker_product(T, gamma))/2
    Q = sp.eye(4).row_join(sp.eye(4))/2
    assert Q*Q.T == sp.eye(4)/2 and C0*Q == Q*C
    assert D.T*C == C*D and D+D.T == 2*D.T*D
    K = D+Q.T*Q
    assert K*K.T != K.T*K and G*K == K.T*G and K.T*C == C*K
    t = sp.symbols("t")
    line = (1-t)*sp.eye(8)+t*K
    p = 1-t/2+t**2/4
    assert sp.expand(exponential(C*line)[255]/exponential(C)[255]-p**2) == 0
    assert sp.cancel(line.det()-p**4) == 0
    assert exponential(C*K)[255]/exponential(C)[255] == sp.Rational(9, 16)
    L = sp.eye(4)-Q*K.inv()*Q.T
    assert L+L.T == 2*L.T*(sp.eye(4)+Q*Q.T)*L and L.T*C0 == C0*L

    # Integrate the fine field in the presence of the positive penalty,
    # then change the contact factor to that of the averaged doubled field.
    # In both cases compare every coefficient in four external odd slots.
    def projected(M, R):
        full = M.row_join(-R.T).col_join(R.row_join(sp.zeros(4)))
        mask = (1 << M.rows)-1
        return {k >> M.rows: v for k, v in exponential(full).items() if k & mask == mask}

    joint = (C*K).row_join(-Q.T*C0).col_join((-C0*Q).row_join(C0))
    terms = {k >> 8: v for k, v in exponential(joint).items() if k & 255 == 255}
    assert terms == multiply({0: exponential(C*K)[255]}, exponential(C0*L))
    source = projected(C*D, Q)
    plus = projected(joint, sp.zeros(4, 8).row_join(sp.eye(4)))
    assert plus == multiply({0: exponential(C0)[15]}, multiply(exponential(C0.inv()), source))
    minus = projected(-C, Q)
    assert minus == multiply({0: exponential(-C)[255]}, exponential(-Q*C.inv()*Q.T))
    corrected = multiply(exponential(-(sp.eye(4)+Q*Q.T)*C0.inv()), plus)
    assert multiply({0: exponential(-C)[255]}, corrected) == multiply(
        {0: exponential(C0)[15]}, multiply(minus, source))


def check_schur():
    # A pair of spin doublets at each of two sites. The first site is retained.
    j = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(j, -j, j, -j)
    chirality = sp.diag(1, 1, -1, -1, 1, 1, -1, -1)
    E = sp.eye(8)
    source = sp.Matrix(2, 8, lambda i, k: int(k == 2+i) + (k+1)**i)
    for rank in [1, 2]:
        x = sp.Matrix([[1, -3], [2, 1], [3, 1], [4, -1]])[:, :rank]
        sign = sp.eye(4)-2*x*(x.T*x).inv()*x.T
        D = (E+chirality*sp.kronecker_product(sign, sp.eye(2)))/2
        assert D.T*C == C*D and D+D.T == 2*D.T*D
        assert 8-D.rank() == 2*(2-rank)
        A = D[4:, 4:]
        lift = sp.eye(4).col_join(-A.inv()*D[4:, :4])
        eff = (D*lift)[:4, :]
        assert D*lift == eff.col_join(sp.zeros(4))
        assert 4-eff.rank() == 8-D.rank() and eff+eff.T == 2*eff.T*eff
        g = chirality[:4, :4]
        assert g*eff+eff*g == 2*eff*g*eff
        skew = C*D
        disc = skew[4:, 4:]
        factor = exponential(disc)[15]
        assert factor**2 == A.det() and factor/exponential(C[4:, 4:])[15] > 0
        # Integrate all four discarded variables with two odd sources.
        full = skew.row_join(-source.T).col_join(source.row_join(sp.zeros(2)))
        actual = {(mask & 15) | ((mask >> 8) << 4): c
                  for mask, c in exponential(full).items() if mask & 240 == 240}
        J = source*lift
        shift = source[:, 4:]*disc.inv()*source[:, 4:].T
        reduced = (C[:4, :4]*eff).row_join(-J.T).col_join(J.row_join(shift))
        assert actual == {mask: factor*c for mask, c in exponential(reduced).items()}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    for check in [check_constants, check_color_and_plaquette, check_pairing,
                  check_spin_and_index, check_twist, check_sources, check_bilinears, check_four_point,
                  check_cell_paths, check_nonnormal, check_schur]:
        check()
        print(f"PASS {check.__name__}")
