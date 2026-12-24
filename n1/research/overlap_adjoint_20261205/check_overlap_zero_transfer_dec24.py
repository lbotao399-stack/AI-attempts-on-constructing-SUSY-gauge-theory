"""Exact finite tests for zero-mass descent and the ordinary lists of #305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
The algebra tests use all slots of their finite matrices. They do not
verify infinite-volume estimates or the interacting gauge integral.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from sympy import Matrix, Rational as F, diag, eye, zeros

counts = Counter()


def test(label, ok):
    if not ok:
        raise AssertionError((label, counts[label]))
    counts[label] += 1


def subsets(n):
    for k in range(n + 1):
        yield from combinations(range(n), k)


def spectra():
    a = Q(1, 3)
    active = zero = 0
    for n in range(1, 5):
        for x in combinations_with_replacement(
                (Q(), Q(1, 11), Q(1, 5), a, Q(4, 5), Q(1)), n):
            v = [u*u for u in x]
            pairs = [u for u in x for _ in range(2)]
            p = [Q(1)]
            for y in v:
                p = [y*l+(1-y)*r for l, r in zip(p+[0], [0]+p)]
            for k in range(n + 1):
                square = sum(p[j]*p[2*k-j] for j in range(2*k+1)
                             if j <= n and 2*k-j <= n)
                test("coefficient proxy", p[k]**2 <= square <= (2*k+1)*p[k]**2)
                test("exact count", p[k] == sum(prod((1-y if i in I else y)
                      for i, y in enumerate(v)) for I in combinations(range(n), k)))
            for w in (a, a/2, Q(1, 5)):
                count = sum(u <= w for u in x)
                d = [a**(2*min(k, count))*prod(v[min(k, count):])
                     for k in range(n+1)]
                for k in range(n+1):
                    g = sum(p[:k+1])
                    test("mixture", d[k] <= g <= (1+n/w**2)**k*d[k])
                    test("maximum", d[k] == max(prod(
                         (a*a if i in I else y) for i, y in enumerate(v))
                         for I in subsets(count) if len(I) <= k))
                for I in subsets(2*n):
                    q = sum(pairs[i] <= w for i in I)
                    weight = a**len(I)*prod(u for j, u in enumerate(pairs)
                                           if j not in I)
                    scaled = prod(a/pairs[j] for j in I if pairs[j] > w)
                    test("complementary pairs",
                         weight**2 <= d[q//2]*d[(q+1)//2]*scaled**2)
                    if weight and p[0] == 0:
                        active += 1
                        test("all null pairs", all(j in I for j, u in
                                                   enumerate(pairs) if u == 0))
                    if p[0] == 0 and q < 2:
                        zero += 1
                        test("incomplete quartet", not weight)
    test("nonempty strata", active and zero)


def interleave():
    for units in (64, 85, 128, 129, 507, 1023, 2051, 8191):
        for T in (1, 2, 3, 4, 9, 27, 81):
            if 64*T > units:
                continue
            two_m = 1 << ((units//(4*T)).bit_length()-1)
            for M in (1, 3, 9):
                for p in range(two_m.bit_length()-1):
                    d = (1 << p)*T
                    step = 2*d
                    offset = (two_m-(1 << p))*2*T
                    test("replica spacing", units-offset >= step and
                         step-T >= d and M*units >= 2*step)
                    test("residue multiplier",
                         Q(2 << p, M*two_m) <= Q(16*d, M*units))
                    test("peak distance", d <= Q(units, 2))
    # Every joint entropy is evaluated as the logarithm of a rational
    # raised to integer mass. This tests the sign and conditioning exactly.
    for seed in range(1, 9):
        m = 6
        law = {s: 1+(seed+sum((i+2)*(1+s[i])*(1+2*s[(i+1) % m])
                               for i in range(m))) % 7
               for s in product((0, 1), repeat=m)}
        full = frozenset(range(m))
        total = sum(law.values())

        @cache
        def entropy(A):
            marginal = Counter()
            for bits, mass in law.items():
                marginal[tuple(bits[i] for i in sorted(A))] += mass
            return Q(total**total, prod(z**z for z in marginal.values()))

        def div(A):
            return Q(2**(len(A)*total))*entropy(full-A)/entropy(full)

        def info(A, B, W):
            return entropy(A | W)*entropy(B | W)/(entropy(W)*entropy(A | B | W))

        for bits in product(range(3), repeat=m):
            A = frozenset(i for i in full if bits[i] == 1)
            B = frozenset(i for i in full if bits[i] == 2)
            if A and B:
                price = div(A)*div(B)/div(A | B)
                test("whole complement", price == info(A, B, full-A-B) >= 1)
        single = prod(div(frozenset([i])) for i in full)
        paired = prod(div(frozenset([i, i+1])) for i in range(0, m, 2))
        test("pair regrouping", single/div(full) >= single/paired >= 1)
        for first in combinations(range(m), m//2):
            second = sorted(full-set(first))
            costs = prod(info(frozenset([x]), frozenset([y]),
                         frozenset(first[:i]) | frozenset(second[:i]))
                         for i, (x, y) in enumerate(zip(first, second)))
            test("paired reveal", costs <= info(frozenset(first),
                 frozenset(second), frozenset()))
        entropy.cache_clear()


def pfaffians(B):
    test("skew", B == -B.T)

    @cache
    def pf(indices):
        if not indices:
            return F(1)
        if len(indices) % 2:
            return F(0)
        i = indices[0]
        return sum(((-1)**(k+1)*B[i, indices[k]]*pf(indices[1:k]+indices[k+1:])
                    for k in range(1, len(indices)) if B[i, indices[k]]), F(0))
    return pf


def bordered(K, rows, contact):
    return K.row_join(-rows.T).col_join(rows.row_join(contact))


def ordered_lists():
    # All 24 spin-color coordinates on two model sites.
    # Pf(C) is positive, and each four-slot block can vanish separately.
    # A disjoint calculation integrates three independent noise births.
    J = Matrix([[0, 1], [-1, 0]])
    c = diag(-J, J)
    C = diag(*([c]*6))
    gamma = diag(*([diag(1, 1, -1, -1)]*6))
    B = Matrix(8, 24, lambda i, j: ((i+2)*(j+3)**3+3*i*i*j+j+i) % 17-8)/19
    a = F(1, 9)
    level = (0, 1, 1, 3, 1, 2, 3, 2)
    tags = range(8)
    ordinary = list(range(2, 8))
    acted = False
    for null, second in product((True, False), (True, False)):
        # Use exact x^2=1/(1+u^2) in nonzero blocks by the Cayley formula.
        U = [None if null else 13, 1 if second else 17, F(3, 4),
             0, F(4, 3), F(12, 5)]
        blocks = []
        for j, u in enumerate(U):
            if u is None:
                blocks.append(zeros(4))
                continue
            Q0 = Matrix([[1, u], [-u, 1]])/F(1+u*u)
            blocks.append(Matrix.diag(Q0, Q0).extract([0, 2, 1, 3], [0, 2, 1, 3]))
        D = diag(*blocks)
        test("circle and charge", D.T*D == (D+D.T)/2 and
             D.T*C == C*D and gamma*D*gamma == D.T)
        small = [j for j, block in enumerate(blocks)
                 if block[0, 0] <= a*a]
        test("low split", small == ([0] if second else [0, 1]))
        eq = B[:2, :]*3
        short = B[2:, :]/3
        rows = (eq*D).col_join(short)
        contact = zeros(8)
        contact[:2, :2] = -eq*D*C.inv()*eq.T
        # One charged four-slot block per noise birth. The signs of the
        # birth Pfaffians are restored in the undivided expression.
        noise = []
        for l in range(1, 4):
            W = zeros(8, 4)
            for i in ordinary:
                if level[i] >= l:
                    W[i, :] = B[i, :4]/3
            rows = rows.row_join(W)
            noise.append(c/3**(l-1))
        direct_interior = diag(C*D, *noise)
        prefactor = prod(-3**(2*l) for l in range(3))
        complete = pfaffians(bordered(direct_interior, rows, contact))
        # Keep only low columns in the undivided ordinary Pfaffian.
        # Recover every high block by its original charge inverse.
        high = zeros(8)
        mixed = zeros(8)
        for i, j in combinations(tags, 2):
            if i < 2 <= j:
                mixed[i, j] = (B[i, :]*C.inv()*B[j, :].T)[0]
            if i >= 2:
                mixed[i, j] = (a*(3**min(level[i], level[j])-1)/2 *
                               B[i, :4]*c.inv()*B[j, :4].T)[0]
        lowrows = zeros(8, 24)
        for j, block in enumerate(blocks):
            pos = slice(4*j, 4*j+4)
            if j in small:
                lowrows[2:, pos] = short[:, pos]
            else:
                high[2:, 2:] += short[:, pos]*(c*block).inv()*short[:, pos].T
        base = pfaffians(bordered(C*D, lowrows, mixed-mixed.T))
        highpf = pfaffians(high)
        for ids in subsets(8):
            left = prefactor*complete(tuple(range(36))+tuple(36+i for i in ids))
            right = F(0)
            for L in subsets(len(ids)):
                chosen = tuple(ids[i] for i in L)
                rest = tuple(24+ids[i] for i in range(len(ids)) if i not in L)
                sign = (-1)**sum(i-j for j, i in enumerate(L))
                right += sign*highpf(chosen)*base(tuple(range(24))+rest)
            test("ordinary list product", left == right)
            if null and len(ids) < 4:
                test("zero quartet", left == 0)
            if null and len(ids) == 4 and left:
                acted = True
        for f in (base, highpf, complete):
            f.cache_clear()
    test("saturation detected", acted)


def prices():
    e = Q(1, 10**8)
    test("trace power", -4*Q(19, 25) < -3-3*e)
    test("short cap", 1+Q(19, 25)-3-2*e < -Q(6, 5))
    test("long cap", 2+Q(19, 25)-6 < -Q(6, 5))
    test("window cost", 1-Q(9, 5) < -Q(1, 2))
    test("height sum", 1-Q(6, 5) < -e/8)
    test("copies", 3-5 == -2 and 3 < 8)
    test("count compression", 4*(1+e/4)-4-2*e == -e)
    for l in range(1, 100):
        test("moment allocation", Q(1, 2)+(2*l-1)*Q(1, 4*l-2) == 1)
        for q in range(l+1):
            h = (l-q)//2
            test("factorial", factorial(2*l) >= l**l*factorial(q)*
                 factorial(h)*factorial(l-q-h))


if __name__ == "__main__":
    spectra()
    interleave()
    ordered_lists()
    prices()
    print("PASS", sum(counts.values()))
    for label, number in sorted(counts.items()):
        print(label, number)
