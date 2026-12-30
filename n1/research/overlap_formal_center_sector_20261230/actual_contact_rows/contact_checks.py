"""Exact #1655 source checks. Run python3 -I -B contact_checks.py with SymPy.

Pinned main 2132234d97c878a75827fbc268fe8642d228f42d, n1/research/
overlap_d11_nonexact_center_flux_20261226/sources.md lines 96-104,
176-220, 250-271, 292-305 and independent_volume/sources.md lines 27-41.
Equation (16) is the moving, undivided identity. (20) and (21) are analytic
bounds in the main sources.md, outside this test.

Two independent computations over Q[i][m,h], h=sqrt(a):
  * anticommuting source AND field variables in the corrected exponential;
  * complementary skew minors for ordinary words, with mixed determinants.
Every subset includes its sign for xi before eta before increasing lambda.
No inversion of D or fieldwise division by a Pfaffian. Source covectors
use ordinary transpose, even for complex components. We test arbitrary
finite covectors with the prescribed powers of a, not a clover distribution.

The q=4 case uses an exact invariant eight-slot subspace of the N=2
I,I,J,J cut with the 184 spectator slots accounted for below. The q=0,2,6
cases are half-circle spin fixtures with actual kernels for q>0. No gauge
realization of those three matrices or integrated estimate is asserted.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb

import sympy as s
from sympy.polys.rings import ring

m, h = s.symbols("m h")
a = h**2
R, mass, root = ring("m,h", s.QQ_I)
zero, one = R.zero, R.one
J = s.Matrix([[0, 1], [-1, 0]])
spinJ = s.diag(J, J)
grade = s.diag(1, 1, -1, -1)
Cs = -spinJ * grade
C = s.diag(Cs, Cs)
Ci = -C
G = s.diag(grade, grade)
identity = s.eye(8)
assert C*Ci == identity and C.T == -C


def pol(mat):
    return tuple(tuple(R.from_expr(x) for x in row) for row in mat.tolist())


def choose(k):
    return combinations(range(k), 2)


def word(mask, count):
    return tuple(j for j in range(count) if mask >> j & 1)


def reversal(k):
    return (-1)**comb(k, 2)


def multiply_pair(wave, i, j, scale):
    """Right multiplication by (1+scale*u_i*u_j), i<j, in exterior order."""
    if not scale:
        return
    mask = (1 << i) | (1 << j)
    for old, value in list(wave.items()):
        if not value or old & mask:
            continue
        crossings = (old >> (i+1)).bit_count() + (old >> (j+1)).bit_count()
        key = old | mask
        wave[key] = wave.get(key, zero) + (-1)**crossings * value * scale


def quadratic(wave, H, start):
    # Literal 1/2 double sum reduces to its upper triangle by skewness.
    assert (H.T + H).expand() == s.zeros(H.rows)
    for i, j in choose(H.rows):
        multiply_pair(wave, start+i, start+j, R.from_expr(H[i, j]))


def exterior(D, E, O, move=(True, True, True), correction=-1):
    """Allow independent freezing of action, force and contact at m=0."""
    Dm = D + m*(identity - D)
    action, force, contact = (Dm if vary else D for vary in move)
    F = a**2 * E / h
    W = a**2 * O * h
    couplings = (F*force).col_join(W)
    n = E.rows + O.rows
    wave = {0: one}
    quadratic(wave, C*action, n)
    # Equation and ordinary sources stand on the left of every field.
    for tag, row in enumerate(pol(couplings)):
        for j, x in enumerate(row):
            multiply_pair(wave, tag, n+j, x)
    # Only terms with the increasing top word of all fields survive.
    out = {mask & ((1 << n)-1): x for mask, x in wave.items()
           if mask >> n == 255 and x}
    quadratic(out, correction*F*contact*Ci*F.T, 0)
    return out


def minor(A, rows, cols):
    return tuple(tuple(A[i][j] for j in cols) for i in rows)


@lru_cache(None)
def det(A):
    if not A:
        return one
    return sum(((-1)**j * x * det(tuple(r[:j] + r[j+1:] for r in A[1:]))
                for j, x in enumerate(A[0]) if x), zero)


@lru_cache(None)
def pf(A):
    if not A:
        return one
    ans = zero
    for j in range(1, len(A)):
        if A[0][j]:
            keep = tuple(i for i in range(1, len(A)) if i != j)
            ans += (-1)**(j-1) * A[0][j] * pf(minor(A, keep, keep))
    return ans


def ordinary(A, W, labels):
    """Field-ordered ordinary insertion via a complementary-minor expansion."""
    if len(labels) % 2:
        return zero
    ans = zero
    for cols in combinations(range(8), len(labels)):
        d = det(minor(W, labels, cols))
        if d:
            rest = tuple(j for j in range(8) if j not in cols)
            shift = sum(c-j for j, c in enumerate(cols))
            ans += (-1)**shift * d * pf(minor(A, rest, rest))
    return ans


def expected(D, E, O):
    """Source order via (16), using no direct source exterior operations."""
    A = pol(C*(D + m*(identity-D)))
    M = pol((a**2*E)*Ci*(a**2*O).T)
    W = pol(h*a**2*O)
    p = pf(A)
    ordinary_word = {word(b, O.rows): ordinary(A, W, word(b, O.rows))
                     for b in range(1 << O.rows)}
    for mask in range(1 << (E.rows + O.rows)):
        I = word(mask, E.rows)
        B = word(mask >> E.rows, O.rows)
        k, ell = len(I), len(B)
        total = zero
        for paired in combinations(B, k):
            unpaired = tuple(j for j in B if j not in paired)
            crossings = sum(i > j for i in paired for j in unpaired)
            mixed = reversal(k) * det(minor(M, I, paired))
            total += ((-1)**crossings * mixed * reversal(ell-k)
                      * ordinary_word[unpaired])
        if k > ell or (k+ell) % 2:
            assert not total
        if k == ell:
            # Eq. (17) in field order uses the finite M here, not M*.
            field = reversal(2*k) * total
            assert field == reversal(k) * (-1)**k * det(minor(M, I, B)) * p
        yield mask, total

def exact_cut():
    """Actual side-two signed SU(2) links, Wilson symbol and spectator product."""
    i = s.I
    sigma = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -i], [i, 0]]),
             s.diag(1, -1))
    X, Y, Z = [-i*p for p in sigma]
    assert X*Y*X.H*Y.H == -s.eye(2)
    wraps = (X, X, Y, Y)
    gamma = [s.kronecker_product(sigma[1], p) for p in sigma]
    gamma.append(s.kronecker_product(sigma[0], s.eye(2)))
    sites = list(product(range(2), repeat=4))
    spectators = {}
    selected = []
    for color in (X, Y, Z):
        shifts, phases = [], []
        for j, U in enumerate(wraps):
            # AP minus times actual conjugation on this color generator.
            A = -U*color*U.H
            eps = 1 if A == color else -1
            assert A == eps*color
            T = s.zeros(16)
            for x, site in enumerate(sites):
                T[x, x ^ (1 << (3-j))] = eps if site[j] else 1
            shifts.append(T)
            phases.append((1, -1) if eps == 1 else (i, -i))
        vectors = []
        for z in product(*phases):
            v = s.Matrix([s.prod(q**u for q, u in zip(z, x)) for x in sites])/4
            vectors.append(v)
            for j in range(4):
                assert shifts[j]*v == z[j]*v
                assert shifts[j].H*v == s.conjugate(z[j])*v
            b = -1 + sum(1-s.re(q) for q in z)
            r2 = b*b + sum(s.im(q)**2 for q in z)
            H0 = b*s.eye(4) + i*sum(
                (s.im(q)*g for q, g in zip(z, gamma)), s.zeros(4))
            H = grade*H0
            assert (H-H.H).expand() == s.zeros(4) and r2 >= 1
            assert (H*H-r2*s.eye(4)).expand() == s.zeros(4)
            D = (s.eye(4) + grade*H/s.sqrt(r2))/2
            sing2 = (1 + b/s.sqrt(r2))/2
            assert (D.H*D-sing2*s.eye(4)).expand() == s.zeros(4)
            if color == Z and z in ((1, 1, 1, 1), (-1, 1, 1, 1)):
                selected.append((D, s.kronecker_product(v, s.eye(4), s.eye(3)[:, 2])))
            else:
                assert sing2 > 0
                spectators[sing2] = spectators.get(sing2, 0) + 1
        V = s.Matrix.hstack(*vectors)
        assert V.H*V == s.eye(16)
    # Two real spin quartets. A real site-color orthogonal completion acts
    # four times, hence determinant +1 (the 4x3 spin/color shuffle is even).
    B = s.Matrix.hstack(*(x[1] for x in selected))
    full_C = s.kronecker_product(s.eye(16), Cs, s.eye(3))
    assert B.T*B == identity and full_C*B == B*C
    assert pf(pol(Cs)) == -one and len(selected) == 2
    assert sum(spectators.values()) == 46
    # The orthogonal complement has positive orientation (-1)^46 at m=1.
    # Its Pfaffian multiplies every active coefficient, including contacts.
    # Four equal singular values per momentum give one squared factor.
    rest = s.prod((m*m+(1-m*m)*x)**k for x, k in spectators.items())
    assert rest.subs(m, 0) > 0 and rest.subs(m, 1) == 1
    D = s.diag(*(x[0] for x in selected))
    assert D == s.diag(0, 0, 0, 0, 1, 1, 1, 1)
    return D, rest


def coeff(wave, neq, left, right):
    idx = sum(1 << i for i in left) + sum(1 << (neq+j) for j in right)
    return wave.get(idx, zero)


def check(D, q, E, O):
    S = G*(2*D - identity)
    assert S == S.H and S*S == identity
    assert D.T*C == C*D and D.rank() == 8-q
    assert D.H*D == D*D.H and D*G + G*D == 2*D*G*D
    assert pf(pol(C)) == one
    actual = exterior(D, E, O)
    nonzero = 0
    for mask, value in expected(D, E, O):
        assert value == actual.get(mask, zero), (q, mask, value, actual.get(mask))
        nonzero += bool(value)
    vacuum = actual[0].as_expr()
    assert vacuum.subs(m, 1) == 1
    assert s.Poly(vacuum, m).terms()[-1][0] == (q//2,)
    for b in range(1 << (E.rows+O.rows)):
        k = (b & ((1 << E.rows)-1)).bit_count()
        ell = (b >> E.rows).bit_count()
        if ell-k < q:
            assert not actual.get(b, zero).evaluate(mass, 0)
    if q:
        # E_2 contains coordinate 7 and pairs against O_6. Exactly q
        # ordinary rows are left, including the full kernel even at q=6.
        sat = coeff(actual, E.rows, (2,), (*range(q), 6)).as_expr()
        assert sat.subs(m, 0) != 0
    print(f"q={q}: {1 << (E.rows+O.rows)} subsets, {nonzero} nonzero, active p_m={vacuum}")
    return actual

def derivative_controls(D):
    """Distinguish all three first-order terms on a zero vacuum."""
    # Each case isolates a different term. The first two pairs are kernel
    # and cutoff respectively. For the mixed source in each case C^-1_01=1,
    # C^-1_23=-1. Pullback uses no conjugation.
    witnesses = [
        ("action", (2,), (3,), -root**8),
        ("force", (0,), (1,), root**8),
        ("subtraction", (0, 1), (0, 1), -root**16),
    ]
    for n, (name, eq, ords, prefactor) in enumerate(witnesses):
        E, O = identity[list(eq), :], identity[list(ords), :]

        def read(move=(True, True, True), correction=-1):
            full = (1 << (len(eq)+len(ords))) - 1
            return exterior(D, E, O, move, correction).get(full, zero)

        all_terms = read()
        assert not all_terms.evaluate(mass, 0)
        first = lambda x: x.diff(mass).evaluate(mass, 0)
        target = first(prefactor*mass*R.from_expr(s.Rational(4, 5)))
        parts = [first(read(tuple(j == k for j in range(3)))) for k in range(3)]
        assert parts[n] == first(all_terms) == target and target
        assert sum(parts, target*0) == target
        assert not first(read(tuple(j != n for j in range(3))))
        frozen = first(read((True, False, False)))
        assert frozen == (target if n == 0 else 0*target)
        print(f"{name}: [m] moving={target.as_expr()}, frozen rows+contact={frozen.as_expr()}")
        if n == 2:
            assert not first(read(correction=0))
            assert first(read(correction=1)) == -target
            # A switched sign and a missing subtraction are distinguishable.
            print("omitted correction gives 0, wrong sign gives", (-target).as_expr())


def cut_controls(D, rest, wave):
    """Genuine lattice failure if either prescribed variation is omitted.

    Here q=4, hence the coefficient to inspect is [m²]. This is a witness
    about source dependence, not the even-sector normalization prescription.
    """
    E = O = identity[:2, :]
    c1 = coeff(wave, 3, (0,), (1,))
    c2 = coeff(wave, 3, (0, 1), (0, 1))
    assert c1 == root**8 * mass**2 and c2 == -root**16 * mass**2
    frozen_force = exterior(D, E, O, move=(True, False, True))
    frozen_contact = exterior(D, E, O, move=(True, True, False))
    assert not coeff(frozen_force, 2, (0,), (1,))
    assert not coeff(frozen_contact, 2, (0, 1), (0, 1))
    # No division by rest or by the vanishing full vacuum.
    assert rest.subs(m, 0) > 0
    print("N=2 moving [m^2] pair / double: a^4*p_rest(0), -a^8*p_rest(0)")
    print("N=2 frozen force / frozen contact: both zero on the indicated tests")


def main():
    if not __debug__:
        raise RuntimeError("Use the stated invocation without -O")
    Dcut, rest = exact_cut()
    # A rational half-overlap with mixing, not an idempotent D.
    W = s.kronecker_product(s.Matrix([[4, 2], [-2, 4]])/5, s.eye(2))
    Dodd = s.diag(0, 0, 1, 1, W)
    fixtures = {0: s.diag(W, W), 2: Dodd, 4: Dcut,
                6: s.diag(0, 0, 0, 0, 0, 0, 1, 1)}
    # Deliberately overlapping complex profiles detect an accidental adjoint.
    E = identity[[0, 1, 7], :]
    E[2, 3], E[2, 4] = s.I, 2
    O = identity[:7, :]
    O[2, 4], O[3, 2], O[4, 6], O[5, 2] = s.I, 1, s.I, 1
    assert E*Ci*O.T != E*Ci*O.H
    for q, D in fixtures.items():
        values = check(D, q, E, O)
        if q == 2:
            # (18) ordinary source pair with opposite field sign.
            P0 = s.diag(1, 1, 0, 0, 0, 0, 0, 0)
            p1 = values[0].as_expr().coeff(m, 1)
            signed = a*(a**2*O)*P0*Ci*(a**2*O).T*p1
            for j, k in choose(O.rows):
                actual = coeff(values, E.rows, (), (j, k)).as_expr().subs(m, 0)
                assert actual == signed[j, k]
            assert p1 == s.Rational(4, 5)
        if q == 4:
            # Scalar spectator polynomial on the full 192-coordinate field.
            assert values[0] == mass**2
            full_sat = coeff(values, 3, (), (0, 1, 2, 3)).as_expr() * rest
            assert full_sat.subs(m, 0) != 0
            print("N=2 cut: 192 slots, 4 exact zero slots, [m^2] vacuum positive")
            cut_controls(D, rest, values)
        if q == 6:
            assert not values[0].diff(mass).evaluate(mass, 0)
    derivative_controls(Dodd)
    # Uncorrected equation-only contact, on cutoff modes 2,3 with Ci[2,3]=-1.
    E0, O0 = identity[[2, 3], :], s.zeros(0, 8)
    p = pf(pol(C*(Dodd+m*(identity-Dodd))))
    for sign in (-1, 0, 1):
        val = exterior(Dodd, E0, O0, correction=sign).get(3, zero)
        assert val == -(1+sign)*root**6*p
    repeated = identity[[0, 0], :]
    duplicate = exterior(Dodd, repeated, identity[[1, 3], :])
    assert not coeff(duplicate, 2, (0, 1), (0, 1))
    print("PASS: 4096 subsets, all mass powers, repeated rows and derivative controls")


if __name__ == "__main__":
    main()
