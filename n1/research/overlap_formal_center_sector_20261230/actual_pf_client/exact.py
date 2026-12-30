"""Exact finite tests for the ordered Majorana wave. Run python3 -I -B exact.py.

Conventions: main 2132234d, overlap_adjoint_20261205/measure_and_chiral.md
§§1–4 and overlap_d11_nonexact_center_flux_20261226/anchors.md. Positive
quadratic exponent, increasing top monomial +1, source variables on the
left. Port f16318c1, YM/CF/Matter/{Rep,Pair}.lean, spin from Lattice/Cliff.
Four modes test the coefficient algebra, without asserting realization by
a gauge field or inferring anything about integrated sector weights.
"""
from itertools import combinations, product
from math import comb
import json
import sympy as s


def equal(lhs, rhs):
    delta = lhs - rhs
    if isinstance(delta, s.MatrixBase):
        delta = [s.expand(v) for v in delta if v != 0]
        if any(v != 0 for v in delta):
            raise AssertionError(delta)
    elif s.expand(delta) != 0:
        raise AssertionError(delta)


def subsets():
    return [t for k in range(5) for t in combinations(range(4), k)]


def pairs(n):
    return combinations(range(n), 2)


def skew(letter):
    out = s.zeros(4)
    for i, j in pairs(4):
        out[i, j] = s.Symbol(f"{letter}{i}{j}")
        out[j, i] = -out[i, j]
    return out


def row_op(row, up):
    return sum((a * u for a, u in zip(row, up)), s.zeros(16))


def fock():
    # Mode zero is the leftmost tensor factor. Parity strings enforce CAR.
    z, u = s.diag(1, -1), s.Matrix([[0, 0], [1, 0]])
    up = [s.kronecker_product(*([z] * i + [u] + [s.eye(2)] * (3-i)))
          for i in range(4)]
    for i, j in product(range(4), repeat=2):
        a, b = up[i], up[j]
        equal(a*b + b*a, s.zeros(16))
        equal(a.T*b.T + b.T*a.T, s.zeros(16))
        equal(a.T*b + b*a.T, int(i == j)*s.eye(16))
    return up


def wave(M, up):
    equal(M.T, -M)
    # Literal half of the double sum, including both triangular halves.
    emit = [row_op(M.row(i), up) for i in range(4)]
    F = sum((up[i]*emit[i] for i in range(4)), s.zeros(16))/2
    F2 = F*F
    equal(F2*F, s.zeros(16))
    w = (s.eye(16) + F + F2/2)[:, 0]
    for i, a in enumerate(up):
        equal(a*F - F*a, s.zeros(16))
        equal(a.T*F - F*a.T, emit[i])
        equal(a.T*w, emit[i]*w)
    return w


def number(slots):
    return sum(1 << (3-i) for i in slots)


def act_rows(w, W, rows, up, left):
    out = w
    for k, i in enumerate(reversed(rows)):
        out = (-1 if left and k % 2 else 1) * row_op(W.row(i), up) * out
    return out


def pf4(M, slots):
    # Closed alternating form, used for every minor of a four-mode pencil.
    if not slots:
        return s.S.One
    if len(slots) % 2:
        return s.S.Zero
    if len(slots) == 2:
        return M[slots]
    return M[0, 1]*M[2, 3] - M[0, 2]*M[1, 3] + M[0, 3]*M[1, 2]


def det_minor_sum(M, W, rows, slots):
    total = s.S.Zero
    for cols in combinations(slots, len(rows)):
        rest = tuple(j for j in slots if j not in cols)
        # Shuffle selected columns to the front of the specified minor.
        moves = sum(slots.index(c)-a for a, c in enumerate(cols))
        total += (-1)**moves * W.extract(rows, cols).det() * pf4(M, rest)
    return total


def exterior_exp(M):
    """Multiply all (1 + M_ij x_i x_j) factors by direct anticommutation."""
    equal(M.T, -M)
    terms = {(): s.S.One}
    for i, j in pairs(M.rows):
        if M[i, j] == 0:
            continue
        for word, value in list(terms.items()):
            if i in word or j in word:
                continue
            sign = 1
            for k in word:
                if k > i:
                    sign = -sign
                if k > j:
                    sign = -sign
            key = tuple(sorted(word + (i, j)))
            terms[key] = terms.get(key, 0) + sign * M[i, j] * value
    return terms


def four():
    up = fock()
    A, C = skew("a"), skew("c")
    m, t = s.symbols("m t")
    M = A + m*(C-A)
    w = wave(M, up)
    for slots in subsets():
        equal(w[number(slots)], pf4(M, slots))
    W = s.Matrix(4, 4, lambda i, j: s.Symbol(f"w{i}{j}"))
    # Expanded with formal variables in eta_0,...,eta_3,lambda_0,...,lambda_3
    # order, independently of the source sign in the creation program.
    H = s.zeros(4).row_join(W).col_join((-W.T).row_join(M))
    terms = exterior_exp(H)
    checked = transforms = 0
    for rows in subsets():
        direct = act_rows(w, W, rows, up, False)
        left = act_rows(w, W, rows, up, True)
        for slots in subsets():
            idx = number(slots)
            equal(direct[idx], det_minor_sum(M, W, rows, slots))
            equal(left[idx], terms.get(rows + tuple(4+i for i in slots), 0))
            equal(left[idx], (-1)**comb(len(rows), 2) * direct[idx])
            checked += 1
        if len(rows) % 2:
            equal(direct[15], 0)
            continue
        # Raw insertions of the charge L use A+tC, unlike mass derivatives.
        d = (4-len(rows))//2
        raw = s.expand(det_minor_sum(A+t*C, W, rows, (0, 1, 2, 3)))
        mass = s.expand(direct[15])
        equal(mass, sum(m**j * (1-m)**(d-j)*raw.coeff(t, j) for j in range(d+1)))
        equal(raw, sum(t**k * (1+t)**(d-k)*mass.coeff(m, k) for k in range(d+1)))
        transforms += 1
    for left in (False, True):
        equal(act_rows(w, W, (0, 1), up, left), -act_rows(w, W, (1, 0), up, left))
        equal(act_rows(w, W, (0, 1, 0), up, left), s.zeros(16, 1))

    # Singular algebraic block. Two missing slots must be filled, even when
    # the first vacuum mass coefficient is nonzero. No inverse at m=0.
    J = s.Matrix([[0, 1], [-1, 0]])
    D = s.diag(0, 0, 1, 1)
    C0 = s.diag(J, J)
    M0 = C0 * (m*s.eye(4)+(1-m)*D)
    v = wave(M0, up)
    equal(v[15], m)
    v0 = v.subs(m, 0)
    equal(v0[15], 0)
    equal(act_rows(v0, W, (0, 1), up, False)[15], W[:2, :2].det())
    equal(act_rows(v0, W, (0, 1), up, True)[15], -W[:2, :2].det())
    equal(act_rows(v0, s.eye(4), (0, 1), up, False)[15], 1)
    equal(act_rows(v0, s.eye(4), (0, 2), up, False)[15], 0)
    return dict(car_matrices=48, affine_wave_slots=16, source_field_pairs=checked,
                mass_transform_pairs=transforms, singular_vacuum="m", saturated_signs=[1,-1])


def orientation():
    J = s.Matrix([[0, 1], [-1, 0]])
    G = s.Matrix([[0,0,1], [0,-1,0], [1,0,0]])
    spin_charge = -s.diag(J, J)*s.diag(1, 1, -1, -1)
    real = s.kronecker_product(spin_charge, s.eye(3))
    port = s.kronecker_product(spin_charge, G)
    top = tuple(range(12))
    for C in (real, port):
        equal(exterior_exp(C)[top], -1)
        # Concatenate two complete site blocks to check the even-site sign.
        equal(exterior_exp(s.diag(C, C))[tuple(range(24))], 1)

    # Use +i sigma_j J/sqrt(2). The negative frame in the earlier bridge
    # differs by a color sign repeated four times per site.
    pauli = (s.Matrix([[0,1],[1,0]]), -s.I*J, s.diag(1,-1))
    q = s.sqrt(2)
    def coords(Y):
        return s.Matrix([Y[0,0], q*Y[0,1], Y[1,1]])
    T = s.Matrix.hstack(*(coords(s.I*X*J/q) for X in pauli))
    equal(T.det(), 1)
    for B in (T, -T):
        equal(B.H*B, s.eye(3))
        equal(B.T*G*B, s.eye(3))
        U = s.kronecker_product(s.eye(4), B)
        equal(U.det(), 1)
        equal(U.T*port*U, real)
    # Recover the symmetric-square action by transforming three basis tensors.
    a,b,c,d = s.symbols("a b c d")
    F = s.Matrix([[a,b],[c,d]])
    Y = (s.diag(1,0), s.Matrix([[0,1/q],[1/q,0]]), s.diag(0,1))
    def rep(g):
        return s.Matrix.hstack(*(coords(g*y*g.T) for y in Y))
    R = s.Matrix(3, 3, lambda i,j: s.trace(pauli[i]*F*pauli[j]*F.adjugate())/2)
    equal(rep(F)*T, T*R)
    equal(rep(-F), rep(F))
    return dict(charge_metrics=2, site_sign=-1, two_site_sign=1, pauli_det=1, site_det=1)


if __name__ == "__main__":
    print(json.dumps(dict(sympy=s.__version__, **four(), **orientation()), sort_keys=True))
