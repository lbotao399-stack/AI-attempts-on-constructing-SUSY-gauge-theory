"""Exact controls for the all-active Haar star, Issue #138 / PR #274.

The Hurwitz group and polynomial likelihood below are finite Fubini controls.
The S^3 moment checks use continuous Haar moment formulas, independently of
the finite-group cubature. No floating-point quadrature or physical pole fit.
"""

from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def multiply(a, b):
    w, x, y, z = a
    u, v, r, s = b
    return (w*u - x*v - y*r - z*s,
            w*v + x*u + y*s - z*r,
            w*r - x*s + y*u + z*v,
            w*s + x*r - y*v + z*u)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def product4(a, b, c, d):
    return multiply(multiply(multiply(a, b), c), d)


identity = (1, 0, 0, 0)
tangent = (0, 1, 0, 0)
hurwitz = [tuple(sign if j == axis else 0 for j in range(4))
           for axis in range(4) for sign in (-1, 1)]
hurwitz.extend(product((Fraction(-1, 2), Fraction(1, 2)), repeat=4))
group = range(len(hurwitz))
assert len(hurwitz) == len(set(hurwitz)) == 24


def check_orientation():
    extra = [(Fraction(3, 5), Fraction(4, 5), 0, 0),
             (Fraction(5, 13), 0, Fraction(12, 13), 0),
             (Fraction(7, 25), 0, 0, Fraction(24, 25))]
    assert multiply(extra[0], extra[1]) != multiply(extra[1], extra[0])
    points = hurwitz + extra
    checks = 0
    for row, q in enumerate(points):
        held = points[(row + 1) % len(points)]
        for n in range(8):
            v = points[(3*row + n) % len(points)]
            p = points[(row + 3*n + 1) % len(points)]
            tail = multiply(multiply(v, held), inverse(p))
            head = multiply(multiply(inverse(v), held), p)
            assert product4(v, held, inverse(p), inverse(q))[0] == dot(q, tail)
            assert product4(v, q, inverse(p), inverse(held))[0] == dot(q, head)
            checks += 2
    return checks


def check_regrouping():
    # Bipartite cycle a->b->c->d->a; integrate a and c. Each target and
    # predictor is noncommuting in general. Both directions occur at each star.
    lookup = {q: i for i, q in enumerate(hurwitz)}
    mult = [[lookup[multiply(x, y)] for y in hurwitz] for x in hurwitz]
    inv = [lookup[inverse(q)] for q in hurwitz]
    re2 = [int(2*q[0]) for q in hurwitz]
    adj11 = [int(2*(q[0]**2 + q[1]**2) - 1) for q in hurwitz]
    # Strictly positive rational class density c(q)=(3+2 Re q)^2/10,
    # normalized for probability Haar on the 24-element group.
    assert sum((3+x)**2 for x in re2) == 10*len(group)
    targets = (3, 12, 15, 19)
    # Correlated, nonuniform finite fine-state/tag mass. Tag weights in
    # each fine state sum to one. "body" and source entries depend on both.
    full_n = full_d = stars_n = stars_d = 0
    independent_ratios = 0
    fibers = 0
    for fine, tag in product(range(2), repeat=2):
        prior = (1 + 2*fine) * (1 + fine + 2*tag)
        tag_mass = Fraction(((1, 3), (3, 2))[fine][tag], (4, 5)[fine])
        mass = prior * tag_mass
        coeff = (-1)**tag * (1 + 2*fine + tag)
        predictors = tuple((5*i + 7*fine + 8*tag + 13) % 24 for i in range(4))
        weights = []
        for v, p in zip(targets, predictors):
            table = [[(3 + re2[mult[mult[mult[v][y]][inv[p]]][inv[x]]])**2
                      for y in group] for x in group]
            weights.append(table)
        wab, wbc, wcd, wda = weights
        for b, d in product(group, repeat=2):
            mark = [coeff * adj11[mult[a][inv[b]]] for a in group]
            # Direct finite joint integral (unnormalized integer sums).
            direct_d = direct_n = 0
            for a, c in product(group, repeat=2):
                w = wab[a][b] * wbc[b][c] * wcd[c][d] * wda[d][a]
                direct_d += w
                direct_n += mark[a] * w
            # Exact two-star elimination with the full joint mark at a,b.
            a_weights = [wab[a][b] * wda[d][a] for a in group]
            c_mass = sum(wbc[b][c] * wcd[c][d] for c in group)
            grouped_d = sum(a_weights) * c_mass
            grouped_n = sum(w*m for w, m in zip(a_weights, mark)) * c_mass
            assert direct_d == grouped_d and direct_n == grouped_n
            full_n += mass*direct_n
            full_d += mass*direct_d
            stars_n += mass*grouped_n
            stars_d += mass*grouped_d
            independent_ratios += mass * Fraction(grouped_n, grouped_d)
            fibers += 1
    # Restore all four Haar and four one-bond normalization constants.
    norm = len(group)**4 * 10**4
    assert full_n/norm == stars_n/norm != 0
    assert full_d/norm == stars_d/norm > 0
    assert full_n/full_d == stars_n/stars_d
    total_mass = sum((1 + 2*f) * (1 + f + 2*k)
                     * Fraction(((1, 3), (3, 2))[f][k], (4, 5)[f])
                     for f, k in product(range(2), repeat=2))
    assert independent_ratios / (len(group)**2 * total_mass) != full_n/full_d
    return fibers


def sphere_moment(a, b):
    # E[q0^(2a) q1^(2b)] for uniform S^3.
    return Fraction(prod(range(1, 2*a, 2)) * prod(range(1, 2*b, 2)),
                    2**(a+b) * factorial(a+b+1))


def check_continuous_series():
    orders = 40
    f = [Fraction(1, 4**k * factorial(k) * factorial(k+1))
         for k in range(orders+1)]
    mixed = 0
    for k in range(orders):
        assert 4*(k+1)*(k+2)*f[k+1] == f[k]  # 4sF''+8F'=F.
        for a in range(k+1):
            b = k-a
            normalizer = factorial(2*a) * factorial(2*b)
            moment = sphere_moment(a, b)
            adjoint = 2*(sphere_moment(a+1, b) + sphere_moment(a, b+1)) - moment
            assert moment/normalizer == comb(k, a)*f[k]
            assert adjoint/normalizer == comb(k, a)*(f[k]-8*(k+1)*f[k+1])
            mixed += 1
    assert f[0] - 8*f[1] == 0 and f[1] - 16*f[2] == Fraction(1, 24)
    # Alternating sign and exact first five terms at s=-16.
    assert sum(f[k]*(-16)**k for k in range(5)) == -Fraction(1, 45)
    assert all(16*f[k+1] < f[k] for k in range(1, orders))
    return orders, mixed


def check_ratio_three_flat_symbol():
    # stage35_20261124/sources/free_blocked_fermion_family.md (1)-(3), b=3.
    # k=(pi,pi,pi,pi) is a continuous comparison symbol. The thermal
    # checkerboard proof samples nearby allowed modes, not this mode itself.
    # Alias labels: sign of sin for +/-pi/3, zero for pi.
    scalar = 0
    spin = [0]*4
    total = 0
    aliases = 0
    for signs in product((-1, 0, 1), repeat=4):
        cosines = [Fraction(1, 2) if sign else -1 for sign in signs]
        weight = prod(Fraction(1 + 2*c, 3)**2 for c in cosines)
        wilson = sum(1-c for c in cosines)
        norm2 = wilson**2 + sum(1-c*c for c in cosines)
        total += weight
        scalar += weight*wilson/norm2
        # Coefficients of the common factor sqrt(3)/2 in each spin channel.
        for mu, sign in enumerate(signs):
            spin[mu] += weight*sign/norm2
        aliases += 1
    assert total == 1 and spin == [0]*4
    assert scalar == Fraction(8844277, 33309864)
    assert 3/(1+scalar) == Fraction(99929592, 42154141)
    return aliases


def check_balanced_responses():
    # Four outgoing and four incoming physical edges at x. Distinct held odd
    # neighbours can have these signs. Each of the tested moments has degree
    # <=4 on S^3, a degree reproduced here by the Hurwitz controls.
    signs = (1, -1, 1, -1, -1, 1, -1, 1)
    halftraces = []
    derivatives = []
    for edge, sign in enumerate(signs):
        held = (sign, 0, 0, 0)
        trace = []
        derivative = []
        for q in hurwitz:
            gx, gy = (q, held) if edge < 4 else (held, q)
            trace.append(product4(identity, gy, identity, inverse(gx))[0])
            derivative.append(product4(tangent, gy, identity, inverse(gx))[0])
        halftraces.append(trace)
        derivatives.append(derivative)
    assert all(sum(trace[row] for trace in halftraces) == 0 for row in group)
    assert all(sum(d) == 0 for d in derivatives)
    marks = [2*(q[0]**2 + q[1]**2)-1 for q in hurwitz]
    assert sum(marks) == 0
    checks = 0
    for i, j, t in product(range(8), range(8), (Fraction(1, 3), Fraction(2), Fraction(17))):
        if i == j:
            continue
        sign = signs[i]*signs[j] * (-1 if (i < 4) != (j < 4) else 1)
        score = [t*t*di*dj for di, dj in zip(derivatives[i], derivatives[j])]
        assert sum(score)/24 == sign*t*t/4
        assert sum(m*s for m, s in zip(marks, score))/24 == sign*t*t/12
        checks += 1
    return checks


def check_incident_ward():
    # Continuous S^3 integral with exact polynomial noise c(h)=1+alpha*h.
    # One integrated root g and eight native bonds, four outgoing and four
    # incoming. This checks Ward normalization, orientation and the adjoint
    # coefficient in a finite marked model, not any fully integrated SYM value.
    axes = [tuple(int(k == j) for k in range(4)) for j in range(1, 4)]
    neg = lambda q: tuple(-x for x in q)

    def factors(slopes, skip=()):
        # Product of (1+s_e*q0) on the unmarked edges.
        poly = [1]
        for e, slope in enumerate(slopes):
            if e not in skip:
                poly = [x + slope*y for x, y in zip(poly + [0], [0] + poly)]
        return poly

    def integral(poly, q0=0, axis=0):
        # Integral of q0^q0 qi^axis times the univariate polynomial.
        return sum(c*sphere_moment((n+q0)//2, axis//2)
                   for n, c in enumerate(poly) if (n+q0)%2 == axis%2 == 0)

    orientations = adjoint = scalar = 0
    for signs in ((1,)*8, (1,1,1,1,1,-1,-1,-1), (1,-1,1,-1,-1,1,-1,1)):
        for i, gen in enumerate(axes):
            col, row = (i+1) % 3, (i+2) % 3  # cyclic imaginary axes
            # d/ds Ad(exp(s gen))(e_col) = [gen,e_col] = 2 e_row.
            left, right = multiply(gen, axes[col]), multiply(axes[col], gen)
            assert tuple(x-y for x, y in zip(left, right)) == tuple(2*x for x in axes[row])
            for e, sign in enumerate(signs):
                base = hurwitz[(e*5+11) % 24]
                target = tuple(sign*x for x in base)
                if e < 4:
                    tangent_e = multiply(gen, target)
                else:
                    tangent_e = neg(multiply(target, gen))
                    # Incoming native left-chart generator is -Ad(V_e) gen.
                    left_gen = neg(multiply(multiply(target, gen), inverse(target)))
                    assert tangent_e == multiply(left_gen, target)
                for q in hurwitz:
                    predictor = multiply(q, base) if e < 4 else multiply(base, inverse(q))
                    assert dot(target, predictor) == sign*q[0]
                    assert dot(tangent_e, predictor) == sign*q[i+1]
                    orientations += 1

            for alpha in (Fraction(1, 4), Fraction(2, 3)):
                slopes = [alpha*s for s in signs]
                density = factors(slopes)
                z = integral(density)
                # Normalized conditional E Ad(g) = m I by class symmetry.
                m = (2*integral(density, q0=2) + 2*integral(density, axis=2) - z)/z
                assert z > 0 and m != 0
                for d in (Fraction(-4, 3), Fraction(7, 5)):
                    # Selected row,col entry of Ad(g) is 2(q_col*q_row+q0*q_i).
                    # E[s_e]=0; the three distinct imaginary factors integrate to zero.
                    covariances = [2*d*k*integral(factors(slopes, (e,)), q0=1, axis=2)/z
                                   for e, k in enumerate(slopes)]
                    assert sum(covariances) == 2*d*m != 0
                    adjoint += 1
                for b, k in enumerate(slopes):
                    mixed = [k*l*integral(factors(slopes, (b, e)), axis=2)/z
                             for e, l in enumerate(slopes) if b != e]
                    # Differentiate the invariant scalar sum of all eight scores.
                    # Direct self variation of the polynomial kernel includes -k*q0.
                    self_variation = -k*integral(factors(slopes, (b,)), q0=1)/z
                    assert sum(mixed) + self_variation == 0
                    scalar += 1
    return orientations, adjoint, scalar


def check_paid_path_carrier():
    # Enumerate geodesics independently by the "decrease d_1 by one" rule.
    # Compare to the signed multinomial census, including half-period ties.
    periods = (4, 6, 4, 4)
    sites = list(product(*(range(n) for n in periods)))
    lookup = {q: i for i, q in enumerate(hurwitz)}
    mult = [[lookup[multiply(x, y)] for y in hurwitz] for x in hurwitz]
    inv = [lookup[inverse(q)] for q in hurwitz]
    central_minus = lookup[(-1, 0, 0, 0)]
    one = lookup[identity]
    change = lookup[tangent]
    frame = {x: (5*j + j//11 + 9) % 24 for j, x in enumerate(sites)}
    curved = {(x, mu): (7*j + 5*mu + j//13) % 24
              for j, x in enumerate(sites) for mu in range(4)}
    assert any(mult[f][g] != mult[g][f] for f in frame.values() for g in frame.values())

    def advance(x, mu, sign):
        return tuple((v+sign) % n if i == mu else v for i, (v, n) in enumerate(zip(x, periods)))

    def distances(x, y):
        return [min(abs(a-b), n-abs(a-b)) for a, b, n in zip(x, y, periods)]

    def geodesics(x, y):
        ell = sum(distances(x, y))
        if ell == 0:
            yield ()
            return
        for mu, sign in product(range(4), (-1, 1)):
            v = advance(x, mu, sign)
            if sum(distances(v, y)) == ell-1:
                for tail in geodesics(v, y):
                    yield ((mu, sign),) + tail

    def transport(reads, field, changed=None):
        value = one
        for edge, sign in reads:
            link = field[edge]
            if changed == edge:
                link = mult[change][link]
            value = mult[value][link if sign > 0 else inv[link]]
        return value

    pure = {(x, mu): mult[frame[x]][inv[frame[advance(x, mu, 1)]]]
            for x, mu in curved}
    origin = (0, 0, 0, 0)
    pairs = [(origin, origin), ((3, 5, 3, 3), origin), (origin, (2, 0, 0, 0)),
             (origin, (2, 0, 2, 0)), ((3, 4, 1, 3), (1, 5, 1, 0)),
             ((2, 1, 3, 2), (2, 4, 3, 2)), (origin, (2, 1, 1, 1))]
    paths_checked = read_changes = 0
    for x, y in pairs:
        dist = distances(x, y)
        ell, radius = sum(dist), max(dist)
        tied = sum(2*d == n for d, n in zip(dist, periods))
        census = (2**tied * factorial(ell)) // prod(factorial(d) for d in dist)
        paths = set(geodesics(x, y))
        backward = set(geodesics(y, x))
        assert len(paths) == len(backward) == census
        assert sum(Fraction(1, census) for _ in paths) == 1
        for path in paths:
            assert tuple((mu, -sign) for mu, sign in reversed(path)) in backward
            sites_read, reads = [x], []
            for mu, sign in path:
                u = sites_read[-1]
                v = advance(u, mu, sign)
                sites_read.append(v)
                reads.append(((u if sign > 0 else v, mu), sign))
            assert sites_read[-1] == y and len(set(sites_read)) == ell + 1
            assert len({edge for edge, _ in reads}) == ell <= 4*radius
            assert all(max(distances(x, o)) <= ell for o in sites_read)
            assert all(max(distances(a, b)) <= ell for a, b in product(sites_read, repeat=2))
            assert transport(reads, pure) == mult[frame[x]][inv[frame[y]]]
            value = transport(reads, curved)
            assert transport([(e, -s) for e, s in reversed(reads)], curved) == inv[value]
            for edge, _ in reads:
                # Changing each read in isolation changes its real adjoint,
                # since the new and old fundamental products differ modulo center.
                updated = transport(reads, curved, changed=edge)
                assert updated not in (value, mult[central_minus][value])
                read_changes += 1
            paths_checked += 1
    return paths_checked, read_changes


if __name__ == '__main__':
    orientations = check_orientation()
    fibers = check_regrouping()
    orders, mixed = check_continuous_series()
    aliases = check_ratio_three_flat_symbol()
    responses = check_balanced_responses()
    signed, adjoint_ward, scalar_ward = check_incident_ward()
    paths, reads = check_paid_path_carrier()
    print(f"PASS {orientations} oriented halftraces; "
          f"{fibers} two-star normalization/adjoint fibers; "
          f"{orders} radial ODE orders; {mixed} scalar/adjoint S^3 coefficient pairs; "
          f"{aliases} ratio-three flat Wilson aliases; "
          f"{responses} two-edge mixed score/adjoint responses; "
          f"{signed} native site-gauge orientations; "
          f"{adjoint_ward} adjoint and {scalar_ward} scalar incident Ward identities; "
          f"{paths} shortest path carriers and {reads} native bond-read perturbations")
