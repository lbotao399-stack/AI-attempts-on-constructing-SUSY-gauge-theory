"""Finite source algebra, in source order, with exact coefficients modulo m².

One twelve-slot spin/color factor, normalized by its local Pf(C), as in
occupied_words §2.  Compare the original Berezin integral to an independent
CAR construction of the centered ket.  The paired blocks use the half-overlap
projection formula.  These are algebraic fixtures, not Wilson gauge fields
or estimates of a gauge integral, a scale recursion or its normalization.
"""

import json
from functools import cache
from math import lcm

import sympy as sp


Q = sp.Rational
I = sp.eye(12)
J2 = sp.Matrix([[0, 1], [-1, 0]])
J = sp.kronecker_product(sp.diag(J2, J2), sp.eye(3)).as_mutable()
G = sp.diag(*([1] * 6 + [-1] * 6))
C = -J * G
P = (I + G) / 2
root_a = Q(1, 2)
a = root_a**2


def pfaffians(A, B):
    """Return Pf((A+mB)[S,S]) for any bit mask S, retaining orders 0,1."""
    assert A == -A.T and B == -B.T
    den = lcm(*(int(z.q) for H in (A, B) for z in H))
    edges = [[(1 << j, int(A[i, j]*den), int(B[i, j]*den))
              for j in range(i + 1, A.rows) if A[i, j] or B[i, j]]
             for i in range(A.rows)]

    @cache
    def rec(mask):
        if not mask:
            return 1, 0
        first = mask & -mask
        rem = mask ^ first
        p = dp = 0
        for bit, c, dc in edges[first.bit_length() - 1]:
            if rem & bit:
                sign = (-1)**((rem & (bit - 1)).bit_count())
                u, du = rec(rem ^ bit)
                p += sign*c*u
                dp += sign*(c*du + dc*u)
        return p, dp

    def value(mask):
        weight = den**(mask.bit_count() // 2)
        return tuple(Q(v, weight) for v in rec(mask))

    return value


pf_c = pfaffians(C, sp.zeros(12))((1 << 12) - 1)[0]
assert pf_c == -1 and C**2 == -I


def direct(D, F, U, move_equation=True, move_subtraction=True, order=None):
    """Integrate λ last, with ξ,η on the left and the original self-subtraction."""
    n = F.rows + U.rows

    def form(T, ordinary, moving, subtract):
        R = (F*T if moving else sp.zeros(F.rows, 12)).col_join(ordinary)
        L = sp.zeros(n)
        if subtract:
            L[:F.rows, :F.rows] = -F*T*(-C)*F.T
        H = L.row_join(R).col_join((-R.T).row_join(C*T))
        if order is None:
            return H
        idx = order + list(range(n, n+12))
        return H.extract(idx, idx)

    pf = pfaffians(form(D, U, True, True),
                   form(I-D, sp.zeros(U.rows, 12), move_equation, move_subtraction))
    fields = ((1 << 12) - 1) << n
    return lambda mask: tuple(v/pf_c for v in pf(mask | fields))


def car(ket, i, create):
    bit = 1 << i
    return {mask ^ bit: value*(-1)**((mask & (bit-1)).bit_count())
            for mask, value in ket.items() if bool(mask & bit) != create}


def add(ket, other, weight):
    for key, value in other.items():
        ket[key] = ket.get(key, 0) + weight*value
        if not ket[key]:
            del ket[key]


def wedge(columns):
    state = {0: 1}
    for col in reversed(columns):
        new = {}
        for i, z in enumerate(col):
            if z:
                add(new, car(state, i, True), z)
        state = new
    return state


def X(state, i):
    # X=P_+ J a† + P_- a.  It is X that kills Ω_+ (Dec 28 erratum).
    if i < 3:
        return car(state, i+3, True)
    if i < 6:
        return {m: -z for m, z in car(state, i-3, True).items()}
    return car(state, i, False)


def pairs(first):
    return [w for u in first for w in (u, -J*u)]


omega = wedge(pairs([I[:, i] for i in range(3)]))
assert all(not X(omega, i) for i in range(12))


def centered(state, U, n_eq):
    """Read every ordered U X word, applying its rightmost letter first."""
    result = {}

    def visit(v, end, mask):
        if not v:
            return
        result[mask] = sum(z*v.get(m, 0) for m, z in omega.items())
        for j in range(end):
            w = {}
            for i, c in enumerate(U.row(j)):
                if c:
                    add(w, X(v, i), c)
            visit(w, j, mask | (1 << (n_eq+j)))

    visit(state, U.rows, 0)
    return result


def with_contacts(values, H):
    # Multiply by the exterior exponential, one elementary pair at a time.
    result = dict(values)
    for i in range(H.rows):
        for j in range(i+1, H.rows):
            if not H[i, j]:
                continue
            pair = (1 << i) | (1 << j)
            for mask, value in list(result.items()):
                if value and not mask & pair:
                    dst = mask | pair
                    sign = (-1)**((mask >> i).bit_count() + (mask >> j).bit_count())
                    result[dst] = result.get(dst, 0) + sign*H[i, j]*value
    return result


def reconstructed(psi, F, U):
    marked = {}
    for i in (0, 1, 2, 6, 7, 8):
        add(marked, X(X(psi, i+3), i), G[i, i])
    base = centered(psi, U, F.rows)
    deriv = centered(marked, U, F.rows)
    H = sp.zeros(F.rows + U.rows)
    H[:F.rows, F.rows:] = F*(-C)*U.T
    H -= H.T
    H[F.rows:, F.rows:] = U*(-C)*U.T
    assert H == -H.T
    # The square-root dilation counts only uncontracted centered ordinary slots.
    for mask, value in base.items():
        deriv[mask] = deriv.get(mask, 0) - Q(mask.bit_count(), 2)*value
    return with_contacts(base, H), with_contacts(deriv, H)


def panel():
    # Six rational columns with full-rank polar part, sharing one physical site.
    polar = Q(3, 5)*sp.eye(3).row_join(sp.zeros(3))
    polar[:, 3:] = Q(4, 5)*(sp.eye(3) - Q(2, 3)*sp.ones(3))
    scale = sp.diag(2, 3, 4)
    Y = scale*polar
    assert Y*Y.T == scale**2 and scale.inv()*Y == polar

    def rowset(Z):
        return [a**2 * sp.kronecker_product(sp.eye(4)[:, i], Z[:, p]).as_mutable()
                for p in range(6) for i in range(4)]
    return rowset(polar), rowset(Y)


def site_capacity(rows):
    # q mixed and l ordinary contacts at order q+2l in the ordinary variables.
    # The alternating coefficient is the Pfaffian of their joint skew matrix.
    assert sp.Matrix.hstack(*rows[:12]).rank() == 12
    checks = []
    for n in (12, 13, 14):
        U = root_a*sp.Matrix.hstack(*rows[:n]).T
        for q in range(n % 2, n+1, 2):
            F = sp.Matrix.hstack(*rows[:q]).T/root_a if q else sp.zeros(0, 12)
            B = F*(-C)*U.T
            H = sp.zeros(q).row_join(B).col_join((-B.T).row_join(U*(-C)*U.T))
            val = pfaffians(H, sp.zeros(q+n))((1 << (q+n))-1)[0]
            assert bool(val) == (n == 12)
            checks.append(bool(val))
    return [sum(checks), len(checks) - sum(checks)]


def modes(missing):
    # Color 0 is a mixed pair.  The other two colors allow plus holes,
    # minus particles and coinciding opposite mismatches at fixed index.
    first = [Q(3, 5)*I[:, 0] + Q(4, 5)*I[:, 6]]
    for i in (1, 2):
        if i not in missing:
            first.append(I[:, i])
        if i+6 in missing:
            first.append(I[:, i+6])
    cols = pairs(first)
    W = sp.Matrix.hstack(*cols)
    assert W.T*W == sp.eye(len(cols))
    Pi = W*W.T
    D = P*Pi + (I-P)*(I-Pi)
    P0 = sp.zeros(12)
    for i in missing:
        P0[i, i] = P0[i+3, i+3] = 1
    assert D*P0 == sp.zeros(12) and 12-D.rank() == P0.trace()
    assert D+D.T == 2*D.T*D and D.T == G*D*G
    return D, wedge(cols), P0


def defects(D, P0, c1, polar):
    # A balanced pair detects a frozen D. Two balanced pairs detect a
    # frozen self-subtraction even if each physical equation is varied.
    t_sum = bad_sum = 0
    for e in polar:
        V = e.row_join(C*e).T
        F, U = V/root_a, root_a*V
        full = direct(D, F, U)
        t = (e.T*P0*e)[0]
        b = (e.T*(I-D)*e)[0]
        w = e.dot(e)
        assert 0 <= t <= b
        assert full(9) == (0, c1*w) and full(15) == (0, -c1*w**2)
        assert full(12) == (a*c1*t, a*c1*(w-t))
        frozen = direct(D, F, U, False, False)
        sub = direct(D, F, U, True, False)
        assert full(9)[1] - frozen(9)[1] == c1*t
        assert sub(15)[1] - full(15)[1] == c1*b*t
        t_sum += t
        bad_sum += b*t
    assert t_sum == 2*a**4 and bad_sum >= a**8/6
    return [str(c1*t_sum), str(c1*bad_sum)]


def main():
    polar, Y = panel()
    # Distinct labels with identical first and third equation rows.
    F = sp.Matrix.hstack(polar[12], Y[13], polar[12]).T/root_a
    U = root_a*sp.Matrix.hstack(*polar[4:12]).T
    # Mix chiralities and the true nonzero mixed block into ordinary readings.
    U[0, :] += root_a*Y[0].T
    U[1, :] += root_a*polar[3].T
    U[3, :] += root_a*Y[2].T
    totals = []
    discrepancies = []
    order = [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]
    reordered = []
    for mask in range(1 << len(order)):
        ids = [j for j in order if mask & (1 << j)]
        parity = sum(j > k for i, j in enumerate(ids) for k in ids[i+1:])
        reordered.append((sum(1 << order.index(j) for j in ids), (-1)**parity))
    for missing in ((), (1,), (7,), (1, 8), (1, 2, 8)):
        D, psi, P0 = modes(missing)
        berezin = direct(D, F, U)
        shuffled = direct(D, F, U, order=order)
        zeroth, first = reconstructed(psi, F, U)
        hits = [0, 0]
        for mask in range(1 << (F.rows + U.rows)):
            z, dz = berezin(mask)
            assert (z, dz) == (zeroth.get(mask, 0), first.get(mask, 0))
            mixed, sign = reordered[mask]
            assert shuffled(mixed) == (sign*z, sign*dz)
            if mask & 5 == 5:
                assert not (z or dz)
            hits[0] += int(bool(z))
            hits[1] += int(bool(dz))
        p0, c1 = berezin(0)
        assert p0 == (Q(9, 25) if not missing else 0)
        assert c1 == (Q(9, 25) if len(missing) == 1 else 0)
        if c1:
            discrepancies.append(defects(D, P0, c1, polar))
        # Higher zero lines can still be saturated in the original numerator.
        assert hits[0] and hits[1]
        totals.append([int(P0.trace()), *hits])
    data = {"capacity_nonzero_zero": site_capacity(polar), "source_orders": 2,
            "frozen_defects": discrepancies, "masks_per_block": 1 << (F.rows + U.rows),
            "nullity_nonzero_m0_m1": totals, "pf_c_local": int(pf_c),
            "scope": "paired-block source identities only"}
    print(json.dumps(data, sort_keys=True, separators=(',', ':')))


if __name__ == "__main__":
    main()
