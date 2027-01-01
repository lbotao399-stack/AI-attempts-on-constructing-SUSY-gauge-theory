"""Exact finite checks for the Euclidean Ward test and dyadic powers.

Issue 305, overlap-adjoint-20261205, adjoint overlap E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input 2900fd852f4445a31e641096b644335fddb4e283.
See overlap_ward_rapid_jan01.md (3)–(6) and (13)–(17).
This checks local tensors, exponents and finite contact examples. It does not
establish the analytic estimates or the physical source hypotheses.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product

AXES = range(4)


def tensors(V):
    """V(i, *d) is the d derivative of component i at one point."""
    def B(i, j, *d):
        return V(j, i, *d) - V(i, j, *d)

    def w(j, *d):
        return sum(B(i, j, i, *d) for i in AXES)

    def C(i, j, k, *d):
        value = 3 * B(i, j, k, *d)
        if i == k:
            value -= w(j, *d)
        if j == k:
            value += w(i, *d)
        return Q(value, 2)

    return B, w, C


def check_plateau():
    # V_i(x) = |x|^2 a_i/6, for each basis vector a. Its Hessian is constant.
    for axis in AXES:
        def V(i, j, k):
            return Q(int(i == axis and j == k), 3)

        _, w, C = tensors(V)
        for j in AXES:
            assert w(j) == int(j == axis)
        for i, j, k in product(AXES, repeat=3):
            assert C(i, j, k) == 0


def check_jets():
    # Every term is linear in V and involves at most four derivatives.
    # Unit symmetric derivative jets are the divided-power monomial basis.
    count = 0
    for order in range(5):
        for axis, indices in product(AXES, combinations_with_replacement(AXES, order)):
            def V(i, *d):
                return int(i == axis and tuple(sorted(d)) == indices)

            B, w, C = tensors(V)
            assert sum(w(i, i) for i in AXES) == 0
            for j in AXES:
                assert sum(C(i, j, i) for i in AXES) == 0
            for i, j, k in product(AXES, repeat=3):
                assert B(i, j, k) + B(j, k, i) + B(k, i, j) == 0
                assert C(i, j, k) == -C(j, i, k)
                assert C(i, j, k) + C(j, k, i) + C(k, i, j) == 0
            for i, j in product(AXES, repeat=2):
                assert sum(C(k, i, j, k) for k in AXES) == w(i, j)
                assert sum(C(i, j, k, k) for k in AXES) == w(j, i) - w(i, j)

            # Coefficient of each axial component R_l after both derivatives
            # in C_ijk d_k (*dR)_ij are moved onto the compact test.
            axial = [0] * 4
            for p in permutations(AXES):
                i, j, r, l = p
                sign = (-1)**sum(p[a] > p[b] for a in AXES for b in range(a))
                axial[l] += sign * sum(C(i, j, k, r, k) for k in AXES)
            assert axial == [0] * 4
            count += 1
    assert count == 280
    print("PASS: plateau, hook traces, cyclic sum, both divergences and axial term on", count, "jets")


def check_powers():
    # In (3), t/E = (G/E^6)^alpha. Match powers in both summands.
    alpha = Q(2, 5)
    power = Q(3, 2) * alpha
    assert power == 1 - alpha == Q(3, 5)
    assert Q(7, 2) + Q(3, 2) == 6 - 1 == 5
    assert 2 * 5 - 4 == 6  # R^4 B(E)^2 with R = L/E

    for M in (1, 2, 5, 12, 64):
        delta = Q(M, 24)
        for m in (5, 30):
            N = 1 + max(24, 2*m, (12 + 5*M/delta) // 3)
            assert N > 2*m
            # Ratios to c L_0^-12 2^(-M(n+1)), with L_n = L_0 2^(delta n).
            # The two entries are powers of L_0 and of 2^n, respectively.
            low = (power*(4 - 2*12) + 12, power*(4*delta - 2*M) + M)
            tail = (power*(4 - N) + 12, power*(4 - N)*delta + M)
            assert low == (0, (12*delta - M)/5)
            assert tail == (Q(72 - 3*N, 5), M - delta*(3*N - 12)/5)
            assert low[1] < 0 and tail[0] < 0 and tail[1] < 0
            assert 2*power - 1 == Q(1, 5)  # power of c in the low ratio
    print("PASS: interpolation and dyadic induction powers for M = 1, 2, 5, 12, 64")


def check_budgets():
    # Weights in halves, derivative degrees in whole units. Extra spectator
    # weights may make the total budget negative even for a legal output.
    checked = 0
    for s, incident, output, k in product((1, 2), range(4, 25), range(6, 17), range(6)):
        excess = incident + s - output - 2*k
        if excess < 0 or excess % 4:
            continue
        for incoming_level, others in product(range(4), range(-16, 5, 2)):
            raised = incoming_level + excess//4
            h = incident + 4*incoming_level + others + s
            base = output + others
            child = base + 4*raised
            assert child + 2*k == h
            # Each child monomial, also when one or both truncations are empty.
            for d in range(26):
                assert (2*(k+d) <= h) == (2*d <= child)
                null = -(int(2*d <= child) - int(2*d <= base))
                assert null == -int(base < 2*d <= child)
            checked += 1
    print("PASS: homogeneous truncations and restored null bands on", checked, "rows")


def check_rows():
    # Example with sectors n>=1 of mass 2^-n. Only x is a singleton.
    # y has infinite first moment. All three row evaluations are constant.
    rows = [(1, 1, -1, 0), (2, -1, 0, 1), (-3, 0, 1, -1)]
    rhs = [3, 4, -7]

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))

    for n in range(1, 41):
        x, y = (1 if n == 1 else -1), 2**n
        w = (x, y, y+x-3, y-2*x+4)
        assert [dot(a, w) for a in rows] == rhs
        assert Q(y, 2**n) == 1
    assert Q(1, 2) - Q(1, 4)/(1-Q(1, 2)) == 0
    assert not any(map(sum, zip(*rows))) and sum(rhs) == 0

    # Evaluate the functional on dependent coordinate vectors or extend
    # by zero on the first independent ones. Reject an inconsistent row.
    pivots = {}

    def evaluate(a, value=None):
        a = list(map(Q, a))
        forced = Q(0)
        for j in range(len(a)):
            if not a[j]:
                continue
            factor = a[j]
            if j not in pivots:
                result = Q(0) if value is None else Q(value)
                pivots[j] = [v/factor for v in a], (result-forced)/factor
                return result
            vector, b = pivots[j]
            a = [v-factor*t for v, t in zip(a, vector, strict=True)]
            forced += factor*b
        if value is not None and forced != value:
            raise ValueError("relation violated")
        return forced

    for row, value in zip(rows, rhs, strict=True):
        evaluate(row, value)
    unit = [[int(i == j) for j in range(4)] for i in range(4)]
    evaluate(unit[0], 0)
    u = [evaluate(e) for e in unit]
    assert u == [0, 0, -3, 4] and [dot(a, u) for a in rows] == rhs
    try:
        evaluate(rows[-1], rhs[-1]+1)
    except ValueError:
        pass
    else:
        raise AssertionError("inconsistent numerical contact admitted")
    print("PASS: common row extension, global singleton, inconsistent-row control")


def check_bracket():
    # Act on z^k theta^i eta^j by the two odd derivations
    # d_theta + eta d_z and d_eta + theta d_z. Left derivatives.
    def act(terms, first):
        out = defaultdict(int)
        for (k, i, j), c in terms.items():
            if first and i:
                out[k, 0, j] += c
            if not first and j:
                out[k, i, 0] += c*(-1)**i
            if first and k and not j:
                key = k-1, i, 1
                out[key] += k*c*(-1)**i
            if not first and k and not i:
                key = k-1, 1, j
                out[key] += k*c
        return out

    for k, i, j in product(range(20), range(2), range(2)):
        u = {(k, i, j): 1}
        a = act(act(u, True), False)
        b = act(act(u, False), True)
        both = {p: a.get(p, 0)+b.get(p, 0) for p in a.keys() | b.keys()}
        assert {p: v for p, v in both.items() if v} == (
            {(k-1, i, j): 2*k} if k else {})
    print("PASS: odd bracket including derivatives of coefficients on 80 monomials")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_plateau()
    check_jets()
    check_powers()
    check_budgets()
    check_rows()
    check_bracket()
