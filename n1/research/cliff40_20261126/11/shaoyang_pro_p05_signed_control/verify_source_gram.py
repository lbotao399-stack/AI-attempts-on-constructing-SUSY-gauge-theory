"""Exact complementary source Grams and original Wilson local attenuation.

Requires SymPy. All comparisons use rational or Gaussian-rational arithmetic.
Small full matrices below are declared algebra controls, not gauge ensembles.
The sparse stencil is the literal 4^4 thermal adjoint Wilson operator; it
checks local identities and selected exact Gram compressions, not its full
Pfaffian and not a Haar integral.
"""

from functools import lru_cache
from itertools import combinations, product
import json
import sympy as s

R, ii = s.Rational, s.I


def principal(a, ids):
    return a.extract(ids, ids)


def det(a):
    return s.cancel(a.det(method="domain-ge")) if a.rows else s.Integer(1)


def pfaffian(a):
    @lru_cache(None)
    def sub(ids):
        if not ids:
            return s.Integer(1)
        return s.expand(sum((-1) ** (j + 1) * a[ids[0], ids[j]]
                            * sub(ids[1:j] + ids[j + 1:])
                            for j in range(1, len(ids))))
    return sub


def abs4(x):
    return s.expand((x * s.conjugate(x)) ** 2)


def skew_block(a, b, x):
    z = s.zeros(2)
    B = s.diag(x, -x)
    return (a * s.eye(2)).row_join(B).col_join(
        (-B).row_join(b * s.eye(2)))


def givens(n, i, j, c=R(3, 5), v=R(4, 5)):
    o = s.eye(n)
    o[i, i] = o[j, j] = c
    o[i, j], o[j, i] = -v, v
    return o


def check_full_minor_algebra():
    eps = s.Matrix([[0, 1], [-1, 0]])
    first = skew_block(R(0), R(1), R(2, 5))
    second = skew_block(R(1, 2), R(3, 2), R(1, 5))
    counts = {"even_source_sets": 0, "strict_compressions": 0,
              "negative_vacua": 0, "singular_vacua": 0,
              "saturation_checks": 0, "false_common_vacuum_weight_rejected": 0}
    for size, t in ((4, R(1, 5)), (4, R(1, 2)),
                    (8, R(1, 5)), (8, R(1, 2)), (8, R(1, 10))):
        D0 = first if size == 4 else s.diag(first, second)
        C = s.diag(*([eps] * (size // 2)))
        u = givens(size, 0, 3)
        if size == 8:
            u = givens(size, 2, 5) * u
        phase = s.eye(size)
        phase[1, 1] = ii
        u = phase * u
        assert u.H * u == s.eye(size)
        C = u.conjugate() * C * u.H
        D0 = u * D0 * u.H
        W = (D0 + D0.H) / 2
        assert C.T == -C and C.H * C == s.eye(size)
        assert D0.T * C == C * D0
        assert D0 * D0.H != D0.H * D0
        Dp, Dm = D0 + t * s.eye(size), D0 - t * s.eye(size)
        Ap, Am = C * Dp, C * Dm
        assert Ap.T == -Ap and Am.T == -Am
        Gp, Gm = Dp.H * Dp, Dm.H * Dm
        assert Gp - Gm == 4 * t * W
        Qp = Gp.inv(method="DM")
        norm = pfaffian(C)(tuple(range(size)))
        pp = s.cancel(pfaffian(Ap)(tuple(range(size))) / norm)
        pm = s.cancel(pfaffian(Am)(tuple(range(size))) / norm)
        assert pp.is_Rational and pp > 0 and pm.is_Rational
        counts["negative_vacua"] += int(bool(pm < 0))
        counts["singular_vacua"] += int(bool(pm == 0))
        pf = pfaffian(Am)
        assert det(Gp) == pp ** 4
        for degree in range(0, size + 1, 2):
            for I in combinations(range(size), degree):
                J = tuple(j for j in range(size) if j not in I)
                lhs = abs4(pf(J) / norm)
                gm, gp = det(principal(Gm, J)), det(principal(Gp, J))
                qi = det(principal(Qp, I))
                assert lhs.is_Rational and gm.is_Rational
                assert 0 <= lhs <= gm <= gp
                assert gp == pp ** 4 * qi
                # This is equation (3) to the fourth power, retaining R_I.
                assert lhs <= pp ** 4 * qi * (gm / gp)
                counts["even_source_sets"] += 1
                counts["strict_compressions"] += int(bool(lhs < gm))
                if degree == 0:
                    assert lhs == gm == abs4(pm)
                if degree == size:
                    assert lhs == gm == gp == 1
                    assert pp ** 4 * qi == 1
                    counts["saturation_checks"] += 1
                    # Wrong substitution R_I <- R_empty must fail at saturation.
                    false_bound_fourth = pp ** 4 * qi * (pm / pp) ** 4
                    assert false_bound_fourth < lhs
                    counts["false_common_vacuum_weight_rejected"] += 1
        if pm == 0:
            # A vanishing physical body does not remove the fully saturated term.
            assert pf(()) == 1 and abs4(pm) == 0
    assert counts["strict_compressions"] > 0
    assert counts["negative_vacua"] >= 2 and counts["singular_vacua"] >= 2
    return counts


EPS = s.Matrix([[0, 1], [-1, 0]])
Z2 = s.zeros(2)
PAULI = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -ii], [ii, 0]]), s.diag(1, -1)]
GAMMA = [s.diag(1, 1, -1, -1)] + [
    Z2.row_join(ii * p).col_join((-ii * p).row_join(Z2)) for p in PAULI]
assert all(g.H == g and g * g == s.eye(4) for g in GAMMA)
assert all(GAMMA[a] * GAMMA[b] + GAMMA[b] * GAMMA[a] == s.zeros(4)
           for a in range(4) for b in range(a))
P_MINUS = [(s.eye(4) - g) / 2 for g in GAMMA]
P_PLUS = [(s.eye(4) + g) / 2 for g in GAMMA]
PERIOD = 4
T = R(1, 2592)
QUATERNIONS = [(R(3, 5), R(4, 5), 0, 0),
               (R(1, 3), R(2, 3), R(2, 3), 0),
               (R(1, 2), R(1, 2), R(1, 2), R(1, 2)),
               (R(-3, 5), 0, R(4, 5), 0)]


def adjoint(q):
    a, b, c, d = q
    assert a*a + b*b + c*c + d*d == 1
    return s.Matrix([
        [1 - 2*(c*c+d*d), 2*(b*c-a*d), 2*(b*d+a*c)],
        [2*(b*c+a*d), 1 - 2*(b*b+d*d), 2*(c*d-a*b)],
        [2*(b*d-a*c), 2*(c*d+a*b), 1 - 2*(b*b+c*c)]])


ROTATIONS = [adjoint(q) for q in QUATERNIONS]
assert all(r.T * r == s.eye(3) and r.det() == 1 for r in ROTATIONS)
assert ROTATIONS[0] * ROTATIONS[1] != ROTATIONS[1] * ROTATIONS[0]


def move(x, mu, sign):
    y = list(x)
    y[mu] = (y[mu] + sign) % PERIOD
    return tuple(y)


def link(x, mu):
    # A genuine nonconstant compact field, periodic even across the time seam.
    rot = ROTATIONS[(sum((j + 1) * a for j, a in enumerate(x)) + mu) % 4]
    fermion_sign = -1 if mu == 0 and x[0] == PERIOD - 1 else 1
    return fermion_sign * rot


def add(d, key, val):
    if val:
        d[key] = s.expand(d.get(key, 0) + val)
        if d[key] == 0:
            del d[key]


@lru_cache(None)
def column(index, mass):
    x, spin, color = index
    out = {index: 4 + mass}
    for mu in range(4):
        before, after = move(x, mu, -1), move(x, mu, 1)
        rb, ra = link(before, mu), link(x, mu).T
        for ss, cc in product(range(4), range(3)):
            add(out, (before, ss, cc), -P_MINUS[mu][ss, spin] * rb[cc, color])
            add(out, (after, ss, cc), -P_PLUS[mu][ss, spin] * ra[cc, color])
    return out


@lru_cache(None)
def wcolumn(index):
    x, spin, color = index
    out = {index: s.Integer(4)}
    for mu in range(4):
        before, after = move(x, mu, -1), move(x, mu, 1)
        rb, ra = link(before, mu), link(x, mu).T
        for cc in range(3):
            add(out, (before, spin, cc), -rb[cc, color] / 2)
            add(out, (after, spin, cc), -ra[cc, color] / 2)
    return out


def gram(a, b, mass):
    ca, cb = column(a, mass), column(b, mass)
    return s.expand(sum(s.conjugate(v) * cb.get(i, 0) for i, v in ca.items()))


def check_literal_wilson_stencil():
    anchors = [(0, 0, 0, 0), (3, 0, 0, 0), (0, 3, 0, 0),
               (3, 3, 0, 0), (1, 2, 3, 1), (2, 1, 0, 3)]
    n_diag = n_edges = 0
    Ct = (4 + T) ** 2 + 4
    for x, spin, color in product(anchors, range(4), range(3)):
        a = (x, spin, color)
        wa = wcolumn(a)
        assert wa[a] == 4
        assert gram(a, a, T) == Ct
        assert sum(v * s.conjugate(v) for b, v in wa.items() if b != a) == 2
        n_diag += 1
        for b, wba in wa.items():
            if a != b:
                assert gram(b, a, T) == 2 * (4 + T) * wba
                n_edges += 1
    # Complete columns of the full 4^4 operator, then compressed; not D_J^*D_J.
    pool = [((0, 0, 0, 0), spin, color)
            for spin in range(4) for color in range(3)]
    pool += [((1, 0, 0, 0), spin, color)
             for spin in range(4) for color in range(3)]
    pool += [((3, 0, 0, 0), spin, color)
             for spin in range(4) for color in range(3)]
    subsets = [pool[:j] for j in (2, 4, 6, 8)]
    subsets += [[pool[k] for k in (0, 1, 12, 13)],
                [pool[k] for k in (0, 2, 6, 12, 14, 18)],
                [pool[k] for k in (0, 1, 3, 4, 24, 25, 27, 28)]]
    c = 1 - 16 * T / (24 + 9 * T + T*T)
    assert 0 < c < 1
    for J in subsets:
        j = len(J)
        Gp = s.Matrix(j, j, lambda a, b: gram(J[a], J[b], T))
        Gm = s.Matrix(j, j, lambda a, b: gram(J[a], J[b], -T))
        Wj = s.Matrix(j, j, lambda a, b: wcolumn(J[b]).get(J[a], 0))
        assert Gp - Gm == 4 * T * Wj
        L = sum(s.conjugate(Wj[a, b]) * Wj[a, b]
                for a in range(j) for b in range(j) if a != b)
        assert L <= 2 * j
        assert s.trace(Wj) == 4 * j
        assert s.trace(Wj * Gp) == 4 * j * Ct + 2 * (4 + T) * L
        X = s.cancel(s.trace(Wj * Gp.inv(method="DM")))
        assert X >= R(4 * j, 1) / (24 + 9*T + T*T)
        assert 0 <= det(Gm) / det(Gp) <= c ** j
    return {"physical_sites": PERIOD ** 4, "physical_majorana_dimension": 12 * PERIOD ** 4,
            "exact_diagonal_rows": n_diag, "exact_nearest_entries": n_edges,
            "exact_complement_gram_tests": len(subsets),
            "c_t": str(c), "mass": str(T)}


def main():
    result = {"algebra": check_full_minor_algebra(),
              "literal_wilson_stencil": check_literal_wilson_stencil(),
              "scope": "Exact finite identities only; no Haar integration or cutoff claim.",
              "sympy_version": s.__version__}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
