"""Exact finite algebra controls for the centered canonical source reference.

Two fine spin copies of the three-color adjoint, two retained slots and one
commuting singlet insertion are fixture data. These rational kernels and
three-point slice laws do not simulate Wilson links or establish an RMS bound.
On THIS exterior color space the 24 proper signed permutations give exactly
the SO(3) Haar projector at every degree: exterior powers 0 and 3 of R^3 are
trivial; powers 1 and 2 are the vector representation (Hodge duality).
There are only two spin copies, so the first and second rotation moments suffice.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod


# A key records a Grassmann mask in its low bits and a commuting power above.
Q = 1 << 16
MAX_SOURCE_POWER = 3
ONE = {0: F(1)}


def singleton(i):
    return {1 << i: F(1)}


def add(*polynomials):
    out = {}
    for p in polynomials:
        for key, value in p.items():
            out[key] = out.get(key, 0) + value
    return {key: value for key, value in out.items() if value}


def scale(p, c):
    return {key: c * v for key, v in p.items()} if c else {}


@lru_cache(None)
def wedge_sign(a, b):
    if a & b:
        return 0
    inversions = 0
    while a:
        bit = a & -a
        inversions += (b & (bit - 1)).bit_count()
        a ^= bit
    return (-1) ** (inversions % 2)


def mul(p, r):
    out = {}
    for k, v in p.items():
        i, a = divmod(k, Q)
        for jkey, w in r.items():
            j, b = divmod(jkey, Q)
            if i + j <= MAX_SOURCE_POWER and (sign := wedge_sign(a, b)):
                key = (i + j) * Q + (a | b)
                out[key] = out.get(key, 0) + sign * v * w
    return {key: value for key, value in out.items() if value}


def exp_quadratic(a):
    # Each independent exterior pair squares to zero and commutes with all pairs.
    result = ONE
    for mask, value in a.items():
        assert mask.bit_count() == 2
        result = mul(result, {0: F(1), mask: value})
    return result


def log_unit(z):
    assert z[0] == 1
    x = add(z, scale(ONE, -1))
    y = x
    out = {}
    # q has bookkeeping degree two. Eight odd slots and q^4=0 give max 14.
    for j in range(1, 8):
        out = add(out, scale(y, F((-1) ** (j - 1), j)))
        y = mul(y, x)
    assert not y
    return out


def proper_rotations():
    for perm in permutations(range(3)):
        parity = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        for signs in product((-1, 1), repeat=3):
            if (-1) ** parity * prod(signs) == 1:
                yield perm, signs


ROTATIONS = tuple(proper_rotations())


@lru_cache(None)
def project_basis(mask, spin_copies=2):
    counts = {}
    for perm, signs in ROTATIONS:
        image, factor = 0, 1
        for i in range(8):
            if mask & (1 << i):
                j = i if i >= 3 * spin_copies else i - i % 3 + perm[i % 3]
                if i < 3 * spin_copies:
                    factor *= signs[i % 3]
                factor *= wedge_sign(image, 1 << j)
                image |= 1 << j
        counts[image] = counts.get(image, 0) + factor
    return {key: F(n, len(ROTATIONS)) for key, n in counts.items() if n}


def project(z, spin_copies=2):
    terms = []
    for key, v in z.items():
        degree, mask = divmod(key, Q)
        terms.append({degree * Q + j: v * c for j, c in project_basis(mask, spin_copies).items()})
    return add(*terms)


def diff(z, i):
    """Left Grassmann derivative in canonical eta-first order."""
    bit = 1 << i
    return {key ^ bit: (-1) ** ((key & (bit - 1)).bit_count() % 2) * v
            for key, v in z.items() if key & bit}


def with_singlet_insertions(z):
    # P=sum_a lambda_0a lambda_1a. This fixture uses +q P; for a
    # positive mass-form pair q = -delta. On exp(eta^T lambda) insert P by
    # sum_a d_{0a} d_{1a}, the rightmost left derivative acting first.
    out = z
    for a in range(3):
        dp = diff(diff(out, 3 + a), a)
        out = add(out, {key + Q: v for key, v in dp.items() if key // Q < 3})
    return out


def kernels(t, h, k):
    # t[a] is the (a,3+a) entry of T=-A^{-1}. Two chi slots give K_67=k.
    pairs = {(1 << a) | (1 << (3+a)): F(t[a]) for a in range(3)}
    pairs.update({(1 << i) | (1 << (6+j)): F(h[i][j]) for i in range(6)
                  for j in range(2) if h[i][j]})
    pairs[(1 << 6) | (1 << 7)] = F(k)
    return pairs


def direct_berezin(t, h, k):
    """Raw oriented top coefficient with the original source legs and contacts.

    Integrand: exp[k chi0 chi1 - (lambda-H chi)^t A(lambda-H chi)/2
    + eta^t lambda + q P]. Integrate all six lambda, retaining chi and eta.
    This independent construction also includes every coincident P^j/j!.
    """
    lam = [singleton(8+i) for i in range(6)]
    chi = [singleton(6), singleton(7)]
    shifted = [add(lam[i], *(scale(chi[j], -h[i][j]) for j in range(2)))
               for i in range(6)]
    density = add(ONE, scale(mul(*chi), k))
    for a, contact in enumerate(t):
        quadratic = mul(shifted[a], shifted[3+a])
        density = mul(density, add(ONE, scale(quadratic, -1 / F(contact))))
        density = mul(density, {0: F(1), Q + (1 << (8+a)) + (1 << (11+a)): F(1)})
    # Exactly one term of prod_i (1+eta_i lambda_i) supplies the complementary
    # lambda mask. Its sign includes all crossings, also those with retained chi.
    top = 63 << 8
    result = {}
    for key, v in density.items():
        degree, mask = divmod(key, Q)
        missing = (top ^ (mask & top)) >> 8
        n = missing.bit_count()
        source_mask = missing | (missing << 8)
        sign = (-1) ** (n * (n - 1) // 2) * wedge_sign(source_mask, mask)
        out_key = degree * Q + ((source_mask | mask) & ~top)
        result[out_key] = result.get(out_key, 0) + sign * v
    return {key: val for key, val in result.items() if val}


def interpolation_coefficient(samples, degree):
    """Monomial coefficient from exact forward differences at 0,...,n."""
    differences = samples
    # Newton basis binomial(t,r), represented in ascending powers.
    basis = [F(1)]
    result = {}
    for r in range(len(samples)):
        if degree < len(basis):
            result = add(result, scale(differences[0], basis[degree]))
        differences = [add(b, scale(a, -1)) for a, b in zip(differences, differences[1:])]
        enlarged = [F(0)] * (len(basis) + 1)
        for i, c in enumerate(basis):
            enlarged[i] -= c * r / (r + 1)
            enlarged[i+1] += c / (r + 1)
        basis = enlarged
    return result


def check_triplet_sextic(weights):
    # eta[0..2] constitute one spin triplet; chi[3..5] do not rotate.
    def generated_moment(values):
        polynomials = []
        for x, weight in zip(values, weights):
            a = {(1 << i) | (1 << (3+i)): x for i in range(3)}
            polynomials.append(scale(exp_quadratic(a), weight))
        return project(add(*polynomials), spin_copies=1)

    values = [F(-1), F(2), F(3)]
    mean = sum(w*x for w, x in zip(weights, values))
    reference = log_unit(generated_moment([mean] * 3))
    assert reference[63] == -mean**3
    assert project_basis(7, 1) == {7: 1}  # The oriented color volume is fixed.
    variance = sum(w*(x-mean)**2 for w, x in zip(weights, values))
    third = sum(w*(x-mean)**3 for w, x in zip(weights, values))
    for b in (F(-2), F(-1, 2), F(0), F(1, 3), F(1), F(2)):
        interpolated = [mean + b*(x-mean) for x in values]
        actual = log_unit(generated_moment(interpolated))
        assert actual[63] == -sum(w*x**3 for w, x in zip(weights, interpolated))
        assert actual[63] - reference[63] == -3*mean*b*b*variance - b**3*third
    print(f"6 exact common-H triplet sextics, reference = -({mean})^3")


def pfaffian(entries, idx):
    if not idx:
        return F(1)
    i = idx[0]
    return sum((-1)**(j+1) * entries[i, idx[j]]
               * pfaffian(entries, idx[1:j] + idx[j+1:])
               for j in range(1, len(idx)))


def check_pfaffian_hessian():
    # Compare Pf match recursion against removal of two disjoint matching edges.
    # [t^2] is half the diagonal second derivative and uses unordered edge pairs.
    checks = 0
    for n in (4, 6, 8):
        idx = tuple(range(n))
        edges = tuple(combinations(idx, 2))
        disjoint = [(e, f) for e, f in combinations(edges, 2) if not set(e) & set(f)]
        assert len(disjoint) == 3*comb(n, 4)
        for seed in range(7):
            a = {(i, j): F((5*i + (j+2)*(seed+3) + i*j) % 11 - 5, 2) for i, j in edges}
            d = {(i, j): F(((i+2)*(j+seed+2)+3*i) % 9 - 4, 3) for i, j in edges}
            samples = []
            for t in range(n//2+1):
                at = {e: a[e] + t*d[e] for e in edges}
                samples.append({0: pfaffian(at, idx)})
            coeff = interpolation_coefficient(samples, 2).get(0, 0)
            cofactor_sum = F(0)
            # Uniform Schur bound on the skew operator and every principal compression.
            bnorm = max(sum(abs(a[e]) for e in edges if i in e) for i in idx)
            for e, f in disjoint:
                remaining = tuple(i for i in idx if i not in e and i not in f)
                order = e + f + remaining
                parity = sum(u > v for i, u in enumerate(order) for v in order[i+1:])
                minor = pfaffian(a, remaining)
                assert abs(minor) <= bnorm**(n//2 - 2)
                cofactor_sum += (-1)**parity * d[e]*d[f]*minor
            assert coeff == cofactor_sum
            cap = max(map(abs, d.values()))
            assert abs(coeff) <= 3*comb(n, 4) * bnorm**(n//2-2) * cap**2
            checks += 1
    print(f"{checks} Pfaffian two-edge Hessian checks; unordered edge counts 3,45,210")


def transpose(a):
    return tuple(zip(*a))


def mscale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def msum(*matrices):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*matrices))


def minus(a, b):
    return msum(a, mscale(-1, b))


def mm(a, *rest):
    for b in rest:
        assert len(a[0]) == len(b)
        a = tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in transpose(b)) for row in a)
    return a


def inverse2(a):
    (p, q), (r, s) = a
    return mscale(1 / F(p*s-q*r), ((s, -q), (-r, p)))


def check_conjugacy_bias():
    ident = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
    parameters = [F(n, d) for n in (-2, -1, 1, 2) for d in (3, 7, 31, 101)] + [F(0)]
    for t in parameters:
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        r = ((c, -s, 0), (s, c, 0), (0, 0, 1))
        assert mm(transpose(r), r) == ident
        diff = minus(ident, r)
        gram = mm(transpose(diff), diff)
        # Its two equal nonzero eigenvalues give ||I-R||_op^2 exactly.
        op2 = 4*t*t/(1+t*t)
        assert gram == ((op2, 0, 0), (0, op2, 0), (0, 0, 0))
        orbit = []
        for perm, signs in ROTATIONS:
            g = tuple(tuple(signs[j] if i == perm[j] else 0 for j in range(3)) for i in range(3))
            orbit.append(mm(g, r, transpose(g)))
        normalized_trace = (1+2*c)/3
        assert mscale(F(1, len(orbit)), msum(*orbit)) == mscale(normalized_trace, ident)
        assert 1-normalized_trace == op2/3
    print(f"{len(parameters)} rational conjugacy orbits, op-norm-squared bias exactly one third")


def check_compensated_schur():
    m0 = ((3, 1), (0, 2))  # Real, nonnormal, with a nonselfadjoint inverse.
    r0 = inverse2(m0)
    assert mm(m0, transpose(m0)) != mm(transpose(m0), m0)
    count = nonzero = noncommuting = 0
    for rows in (1, 3):
        for seed in range(1, 9):
            p0 = tuple((F(seed+i, 3), F(1-i, 2)) for i in range(rows))
            for t in (F(-1, 5), F(0), F(1, 13), F(2, 3)):
                d = mscale(t, ((1, seed % 3), (1, 1)))
                a = mscale(t, tuple((i+1, seed-i) for i in range(rows)))
                r = inverse2(msum(m0, d))
                p = msum(p0, a)
                zminus = minus(mm(p, r, transpose(p)), mm(p0, r0, transpose(p0)))
                linear = msum(mm(a, r0, transpose(p0)), mm(p0, r0, transpose(a)),
                              mscale(-1, mm(p0, r0, d, r0, transpose(p0))))
                residual = mm(minus(a, mm(p0, r0, d)), r,
                              minus(transpose(a), mm(d, r0, transpose(p0))))
                assert minus(zminus, linear) == residual
                nonzero += any(x != 0 for row in residual for x in row)
                noncommuting += mm(r0, d) != mm(d, r0)
                count += 1
    assert nonzero and noncommuting
    print(f"{count} exact nonnormal rectangular Schur sandwiches, {nonzero} nonzero remainders")


def check_physical_mass_sign():
    # One physical site, color-major spin order, I_color ⊗ (sigma_1 ⊗ epsilon).
    # Each (0,3) pair has C=+1, each (1,2) has C=-1. Work in the complete
    # 12-eta algebra, all powers 0..6 of delta, without the prior q truncation.
    pairs = tuple((4*c+i, 4*c+j, v) for c in range(3)
                  for i, j, v in ((0, 3, 1), (1, 2, -1)))
    full = (1 << 12) - 1
    for m in (F(-2, 3), F(1, 2), F(3)):
        # Expand the original oriented Berezin integrand at mass m+delta.
        # Choices 0,m,delta select one term in 1-(m+delta) C_ij lambda_i lambda_j.
        raw = {}
        for choices in product(range(3), repeat=6):
            lam = power = 0
            coeff = F(1)
            for choice, (i, j, v) in zip(choices, pairs):
                if choice:
                    ij = (1 << i) | (1 << j)
                    coeff *= wedge_sign(lam, ij) * -v * (m if choice == 1 else 1)
                    lam |= ij
                    power += choice == 2
            # exp(eta^t lambda) contributes exactly the complementary eta mask.
            # Move the missing lambda through the ascending eta word first.
            eta = full ^ lam
            n = eta.bit_count()
            coeff *= (-1)**(n*(n-1)//2) * wedge_sign(eta, lam)
            key = power*Q + eta
            raw[key] = raw.get(key, 0) + coeff
        oriented_vacuum = raw[0]
        assert oriented_vacuum == -m**6
        normalized = scale(raw, 1 / oriented_vacuum)

        # Independent source-space computation. T = -(m C)^{-1} = C/m.
        contact = {(1 << i) | (1 << j): v/m for i, j, v in pairs}
        derived = exp_quadratic(contact)
        for i, j, v in pairs:
            # lambda_i lambda_j is represented by left d_i d_j (j acts first).
            # delta appears with the original minus sign from the physical mass.
            marked = diff(diff(derived, j), i)
            derived = add(derived, {key+Q: -v*x for key, x in marked.items()})
        assert derived == normalized  # All masks, including zero coefficients.
        assert {key//Q for key in normalized} == set(range(7))
        for j in range(7):
            assert normalized[j*Q] == comb(6, j)/m**j
        assert normalized[full] == 1 / oriented_vacuum
        assert all(j*Q+full not in normalized for j in range(1, 7))
    print("3 complete 12-slot mass fixtures, all 4096 eta masks and physical delta^0..6")


def check():
    assert len(ROTATIONS) == 24
    for i, j in product(range(3), repeat=2):
        assert not project_basis(1 << i)
        expected = {(1 << a) | (1 << (3+a)): F(1, 3) for a in range(3)} if i == j else {}
        assert project_basis((1 << i) | (1 << (3+j))) == expected

    fixtures = [
        ([F(1, 2), -1, 1], [(1, -1), (2, 1), (1, 2), (-2, 1), (1, 1), (2, 3)], 2),
        ([1, F(-1, 3), F(1, 2)], [(2, 1), (0, 1), (-1, 1), (1, 2), (1, -1), (1, 1)], -3),
        ([F(1, 4), F(-1, 2), F(1, 5)], [(1, 2), (1, -2), (1, 1), (1, 1), (-2, 1), (0, 2)], 1),
    ]
    exponents = [kernels(*data) for data in fixtures]
    raw = [direct_berezin(*data) for data in fixtures]
    signed = [p[0] for p in raw]
    assert signed == [-2, -6, -40]  # Common oriented top-coefficient convention.
    for a, p in zip(exponents, raw):
        fiber = exp_quadratic(a)
        assert scale(p, 1 / p[0]) == with_singlet_insertions(fiber)
        assert with_singlet_insertions(project(fiber)) == project(with_singlet_insertions(fiber))
    scalar_tags = (3, 2, 1)
    denominator = sum(tag * s for tag, s in zip(scalar_tags, signed))
    weights = [tag * s / denominator for tag, s in zip(scalar_tags, signed)]
    assert weights == [F(3, 29), F(6, 29), F(20, 29)]
    check_triplet_sextic(weights)
    check_pfaffian_hessian()
    check_conjugacy_bias()
    check_compensated_schur()
    check_physical_mass_sign()
    raw_joint = scale(project(add(*(scale(p, tag) for p, tag in zip(raw, scalar_tags)))),
                      1 / denominator)

    def average(objects):
        return add(*(scale(p, w) for p, w in zip(objects, weights)))

    mean = average(exponents)
    reference = log_unit(with_singlet_insertions(project(exp_quadratic(mean))))
    assert any(key < Q and key.bit_count() == 4 for key in reference)
    assert reference != log_unit(with_singlet_insertions(exp_quadratic(project(mean))))
    # A proof marker b interpolates the fluctuating kernels, independently of
    # the physical insertion q. Polynomial degree <= 7 for log on q^4=0:
    # each kernel factor uses two odd slots or one q after insertion.
    logs = []
    for b in range(8):
        physical = []
        for a in exponents:
            interpolated = add(mean, scale(add(a, scale(mean, -1)), b))
            physical.append(exp_quadratic(interpolated))
        moment = with_singlet_insertions(project(average(physical)))
        if b == 1:
            assert moment == raw_joint
        logs.append(add(log_unit(moment), scale(reference, -1)))
    assert not logs[0]
    assert not interpolation_coefficient(logs, 1)
    quadratic = interpolation_coefficient(logs, 2)
    assert any(key < Q and key.bit_count() == 4 for key in quadratic)
    assert 2 * Q in quadratic  # The connected coincident singlet has a variance.
    print(f"signed denominator {denominator}, normalized slice weights {weights}")
    print("3 oriented Berezin/complete K,H,T/contact comparisons, all 4 singlet orders")
    print(f"8 exact connected-log interpolation nodes, {len(quadratic)} nonzero second-order coefficients")
    print(f"[b^2 q^2] at zero odd sources = {quadratic[2 * Q]}; all [b^1] vanish")
    print("shared projector differs from exponentiating separately projected words: PASS")


if __name__ == "__main__":
    check()

