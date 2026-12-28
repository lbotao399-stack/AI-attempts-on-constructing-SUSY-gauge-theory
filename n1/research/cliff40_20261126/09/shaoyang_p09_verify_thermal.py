"""Exact thermal Wilson contact diagnostic; standard library only.

P09 reproducible finite check. Flat spatially constant Wilson sector,
AP time and periodic spatial directions. It retains the physical L factors.
"""
from fractions import Fraction as F
import itertools
import json


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def trans(a):
    return list(map(list, zip(*a)))


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, x):
    return [[x * y for y in r] for r in a]


def mul(a, b):
    bt = trans(b)
    return [[sum((x * y for x, y in zip(r, c)), F(0)) for c in bt] for r in a]


def inverse(a):
    n = len(a)
    z = [list(a[i]) + ident(n)[i] for i in range(n)]
    for j in range(n):
        p = next(i for i in range(j, n) if z[i][j])
        z[j], z[p] = z[p], z[j]
        pivot = z[j][j]
        z[j] = [x / pivot for x in z[j]]
        for i in range(n):
            if i != j and z[i][j]:
                c = z[i][j]
                z[i] = [x - c * y for x, y in zip(z[i], z[j])]
    return [r[n:] for r in z]


def determinant(a):
    if not a:
        return F(1)
    n = len(a)
    z = [list(r) for r in a]
    out = F(1)
    for j in range(n):
        candidates = [i for i in range(j, n) if z[i][j]]
        if not candidates:
            return F(0)
        p = candidates[0]
        if p != j:
            z[j], z[p] = z[p], z[j]
            out *= -1
        pivot = z[j][j]
        out *= pivot
        for i in range(j + 1, n):
            if z[i][j]:
                c = z[i][j] / pivot
                z[i] = [x - c * y for x, y in zip(z[i], z[j])]
    return out


def power(a, n):
    result = ident(len(a))
    for _ in range(n):
        result = mul(result, a)
    return result


def shift(n, seam=None):
    a = [[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        a[i][(i + 1) % n] = F(-1 if seam is not None and i == seam % n else 1)
    return a


def signed_cells(n, L):
    """E/sqrt(L) is Q on normalized spatial constants, seam n-1."""
    assert n % L == 0 and L % 2 == 1
    e = [[F(0) for _ in range(n)] for _ in range(n // L)]
    for x in range(n // L):
        for r in range(-(L // 2), L // 2 + 1):
            winding, j = divmod(L * x + r, n)
            e[x][j] = F(-1 if winding % 2 else 1)
    return e


def schur(d, e, L):
    # Q=E/sqrt(L), D_out=L(I-Q(D+Q^TQ)^-1 Q^T).
    a = add(d, scale(mul(trans(e), e), F(1, L)))
    return add(scale(ident(len(e)), F(L)), scale(mul(mul(e, inverse(a)), trans(e)), F(-1)))


def strings(a):
    return [[str(x) for x in r] for r in a]


def run_case(nfinal, m, L=3):
    n = nfinal * L * L
    t = shift(n, n - 1)
    assert power(t, n) == scale(ident(n), F(-1))
    # gamma_0=+1 gives D+=(1+m)I-T^T, opposite spin is D+^T.
    d = add(scale(ident(n), 1 + m), scale(trans(t), F(-1)))
    e1, e2, e9 = signed_cells(n, L), signed_cells(n // L, L), signed_cells(n, L * L)
    assert mul(e2, e1) == e9
    assert mul(e1, trans(e1)) == scale(ident(n // L), F(L))
    assert mul(e2, trans(e2)) == scale(ident(nfinal), F(L))
    assert mul(e9, trans(e9)) == scale(ident(nfinal), F(L * L))
    d1 = schur(d, e1, L)
    d2 = schur(d1, e2, L)
    reset = schur(d, e9, L * L)
    cov2, covreset = inverse(d2), inverse(reset)
    h = scale(mul(mul(e9, inverse(d)), trans(e9)), F(1, L * L))
    assert cov2 == scale(add(scale(ident(nfinal), F(L + 1)), h), F(1, L * L))
    assert covreset == scale(add(ident(nfinal), h), F(1, L * L))
    delta = add(cov2, scale(covreset, F(-1)))
    assert delta == scale(ident(nfinal), F(1, L))
    assert d2 != reset
    # Pairing gamma0+/- with original C gives a skew physical Majorana matrix.
    assert schur(trans(d), e1, L) == trans(d1)
    assert schur(trans(d1), e2, L) == trans(d2)
    # Scalar factors are kept: each gamma0+ determinant occurs to power 6
    # in the full 4-spin x 3-color Majorana Pfaffian ratio.
    a1 = add(d, scale(mul(trans(e1), e1), F(1, L)))
    a2 = add(d1, scale(mul(trans(e2), e2), F(1, L)))
    ar = add(d, scale(mul(trans(e9), e9), F(1, L * L)))
    a_composed = add(d, scale(mul(trans(e9), e9), F(1, L * L * (L + 1))))
    body_seq = (determinant(a1) / (F(L) ** len(e1))
                * determinant(a2) / (F(L) ** nfinal)) ** 6
    body_reset = (determinant(ar) / (F(L * L) ** nfinal)) ** 6
    body_composed = (determinant(a_composed) / (F(L * L, L + 1) ** nfinal)) ** 6
    assert body_seq == body_composed
    assert body_seq == (determinant(d) / determinant(d2)) ** 6
    assert body_reset == (determinant(d) / determinant(reset)) ** 6
    assert body_seq != body_reset
    # Original fine sources: matrix contact and mixed coefficient, separate
    # from the new final diagnostic probe. Intermediate elimination retains
    # the complete matrix, with no scalar replacement of its color/field part.
    m22 = add(scale(ident(len(e1)), F(L)), scale(mul(trans(e2), e2), F(1, L)))
    first_eliminate_chi = add(a1, scale(mul(mul(trans(e1), inverse(m22)), e1), F(-1)))
    assert first_eliminate_chi == a_composed
    assert mul(mul(trans(e1), inverse(m22)), trans(e2)) == scale(trans(e9), F(1, L + 1))
    out = {'fine_temporal_period': n, 'final_temporal_period': nfinal,
           'L': L, 'mass': str(m), 'contact_difference_diagonal': str(delta[0][0]),
           'matrix_difference_nonzero': d2 != reset, 'seam_and_block_composition': 'exact',
           'gamma0_partner_transpose': 'exact',
           'Pfaffian_scalar_normalization': 'exact',
           'original_fine_source_matrix_contacts': 'exact'}
    if m == 0:
        gs, gr = inverse(a_composed), inverse(ar)
        bs, br = scale(mul(gs, trans(e9)), F(1, L + 1)), mul(gr, trans(e9))
        out.update(d2=strings(d2), reset=strings(reset), projected_covariance=strings(h),
                   body_seq=str(body_seq), body_reset=str(body_reset),
                   original_fine_source_contact_center_seq=str(gs[0][0]),
                   original_fine_source_contact_center_reset=str(gr[0][0]),
                   original_mixed_fine_center_final_center_seq=str(bs[0][0]),
                   original_mixed_fine_center_final_center_reset=str(br[0][0]))
    return out


def exterior_mul(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            swaps = sum((j & ((1 << n) - 1)).bit_count()
                        for n in range(i.bit_length()) if i & (1 << n))
            c[i | j] = c.get(i | j, F(0)) + (-1) ** swaps * x * y
    return {k: v for k, v in c.items() if v}


def exterior_exp(a):
    out = term = {0: F(1)}
    for k in range(1, 7):
        term = {i: x / k for i, x in exterior_mul(term, a).items()}
        out = dict(out)
        for i, x in term.items():
            out[i] = out.get(i, F(0)) + x
    return {i: x for i, x in out.items() if x}


def contact_polynomial(delta):
    # Actual physical ordering ((site*3+color)*4+spin).
    # C03=+1, C12=-1, C^-1=-C, so -z^T Delta C^-1 z/2
    # is sum_ab Delta_ab (z_a0 z_b3-z_a1 z_b2).
    quadratic = {}
    for a in range(3):
        for b in range(3):
            for s, t, sign in [(0, 3, 1), (1, 2, -1)]:
                term = exterior_mul({1 << (4 * a + s): F(1)},
                                    {1 << (4 * b + t): sign * delta[a][b]})
                for i, x in term.items():
                    quadratic[i] = quadratic.get(i, F(0)) + x
    return exterior_exp(quadratic)


def weighted_norm(poly, weights):
    out = F(0)
    for mask, c in poly.items():
        w = F(1)
        for j in range(len(weights)):
            if mask & (1 << j):
                w *= weights[j]
        out += abs(c) * w
    return out


def minor_sum(delta, weights, spin_a, spin_b):
    out = F(0)
    for k in range(4):
        for I in itertools.combinations(range(3), k):
            for J in itertools.combinations(range(3), k):
                minor = determinant([[delta[i][j] for j in J] for i in I])
                w = F(1)
                for i in I:
                    w *= weights[4 * i + spin_a]
                for j in J:
                    w *= weights[4 * j + spin_b]
                out += abs(minor) * w
    return out


def colored_cell_control():
    v = [F(1, 3), F(2, 3), F(2, 3)]
    vv = [[x * y for y in v] for x in v]
    cross = [[F(0), -v[2], v[1]], [v[2], F(0), -v[0]], [-v[1], v[0], F(0)]]
    R = add(add(scale(ident(3), F(3, 5)), scale(vv, F(2, 5))), scale(cross, F(4, 5)))
    assert mul(R, trans(R)) == ident(3) and determinant(R) == 1
    # Literal 4-D all-shortest-path recurrence, one nonidentity center link;
    # negative time displacement crosses the AP seam and keeps its minus sign.
    origin = (0, 0, 0, 0)
    pi = {}
    G = scale(ident(3), F(0))
    offsets = sorted(itertools.product(range(-1, 2), repeat=4), key=lambda r: sum(abs(x) for x in r))
    for r in offsets:
        length = sum(abs(x) for x in r)
        if not length:
            pi[r] = ident(3)
        else:
            a = scale(ident(3), F(0))
            for mu in range(4):
                if r[mu]:
                    pred = list(r)
                    pred[mu] -= r[mu]
                    pred = tuple(pred)
                    edge = R if pred == origin and mu == 0 and r[mu] == 1 else ident(3)
                    if mu == 0 and r[mu] == -1:
                        edge = scale(edge, F(-1))
                    a = add(a, scale(mul(pi[pred], edge), F(1, length)))
            pi[r] = a
        G = add(G, scale(mul(pi[r], trans(pi[r])), F(1, 81)))
    alpha = F(68, 1215)
    assert G == add(scale(ident(3), 1 - alpha), scale(vv, alpha))
    delta = scale(add(scale(ident(3), F(2)), G), F(1, 9))
    assert delta[0][1] == F(136, 98415)
    poly = contact_polynomial(delta)
    assert poly[(1 << 0) | (1 << 7)] == delta[0][1]
    # A scalar matrix contact loses this actual mixed-color coefficient.
    assert contact_polynomial(scale(ident(3), delta[0][0])).get((1 << 0) | (1 << 7), 0) == 0
    norms = []
    for weights in [[F(1)] * 12, [F(j + 1, 13) for j in range(12)], [F(2, j + 1) for j in range(12)]]:
        norm = weighted_norm(poly, weights)
        exact_minors = minor_sum(delta, weights, 0, 3) * minor_sum(delta, weights, 1, 2)
        assert norm == exact_minors
        flat = contact_polynomial(scale(ident(3), F(1, 3)))
        flat_expected = F(1)
        for color in range(3):
            flat_expected *= (1 + weights[4 * color] * weights[4 * color + 3] / 3)
            flat_expected *= (1 + weights[4 * color + 1] * weights[4 * color + 2] / 3)
        assert weighted_norm(flat, weights) == flat_expected
        norms.append(str(norm))
    return {'literal_4d_path_offsets': len(offsets), 'G': strings(G),
            'mixed_color_contact_coefficient': str(delta[0][1]),
            'scalarized_negative_control': 'detected',
            'full_contact_nonzero_coefficients': len(poly),
            'exact_unequal_weight_minor_checks': len(norms)}


if __name__ == '__main__':
    out = [run_case(2, F(0)), run_case(4, F(0)), run_case(4, F(1, 58320))]
    print(json.dumps({'status': 'PASS', 'cases': out, 'non_scalar_contact': colored_cell_control(),
                     'scope': 'finite exact thermal flat Wilson spatial-constant sector; no gauge integral'}, indent=2))
