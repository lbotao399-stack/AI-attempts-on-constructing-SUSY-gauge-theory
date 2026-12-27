#!/usr/bin/env python3
"""Exact finite checks for equation insertions on measured cells, #305.

The analytic hypotheses, limiting estimates and physical conclusions
are in the cited proofs. Python 3 and SymPy.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import re

from sympy import Matrix, Rational, eye, zeros


PINS = {
    "../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md": "6dc049b49cee78b5b1e9a71b4d10fd00046204ea",
    "gauge_weight.md": "b48862a87ad76d1e70707bb647f582671a73238f",
    "overlap_channel_regular_dec27.md": "6393df347b18e59c4a1f82137f14bf22df8dbb6d",
    "overlap_channel_rough_dec27.md": "b6916fe451b79e9b3055ce184e9b7e9196dbba6a",
    "overlap_channel_step_dec27.md": "328d10ad20e7a524510b4b4fa05ad884f96c83eb",
    "overlap_channel_transport_dec27.md": "02fd3ce9e20f27a6548e8d090100dced22ef2bc2",
    "overlap_coincident_marks_amplitudes_dec26.md": "b5259b2528e7d2dc58d7c881d8e7f6a835636a36",
    "overlap_coincident_marks_cover_dec26.md": "87856cdc0193ef70861945142f15425da0555f2b",
    "overlap_coincident_marks_joint_dec26.md": "a3348140cdf037f67baf19cd973978ded77665be",
    "overlap_coincident_marks_local_dec26.md": "63265d27875b070485be750f12df15deb2480396",
    "overlap_coincident_marks_passage_dec26.md": "07ba6c3577f121e5e19d18a2696a878d1976f1ef",
    "overlap_coincident_marks_probes_dec26.md": "2d4b951246160c7775e13452f5ff34a7405d85ea",
    "overlap_coincident_marks_short_dec26.md": "0b96b8700d3fddc70fd4a95ace221cf8b8d4e113",
    "overlap_coincident_marks_source_dec26.md": "4a7b02bd999b354ad9bae84ba4b2abece8858b4b",
    "overlap_coincident_marks_squares_dec26.md": "31f226116b807d4c9c47e16294f860d50a0b0911",
    "overlap_complete_breaking_dec26.md": "5a929d45142dc5b2042a37236fb186f63c0bc7cb",
    "overlap_composite_contacts_dec25.md": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_curvature_projection_dec27.md": "dc0b08dd826d19f136e698d31c973742f24b7e44",
    "overlap_dimension_four_batches_dec27.md": "ba74552ecbb592d43686ca57ebbec53f13af80ee",
    "overlap_division_bonds_dec24.md": "0157b76ac8630424d3350289350ca878c2e59a84",
    "overlap_division_conditional_dec25.md": "4d84092270ce5f5e2ca81398c493a138155552e5",
    "overlap_division_moving_dec24.md": "b5982635eb9b6684ffd25ef458cc7a617da4b343",
    "overlap_division_passage_dec24.md": "3bd287a89c41638c7a064e2696c8ba85c6715346",
    "overlap_division_retained_dec24.md": "59e21bc5fe4d4585840a014a9160bcfbcc16b8d2",
    "overlap_equation_application_dec27.md": "dec450381688d2fd4f7a8bd12cf6a28cea29098d",
    "overlap_equation_cells_dec27.md": "af4875a1a1c794cbd60fcc41e5de0e926ca04fb3",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_contacts_dec27.md": "6cedeb16068724934f00b64d74d5d7a1912d32c1",
    "overlap_equation_curvature_dec27.md": "0e836e7dd081b9be914b7d5d1250124e2c7264eb",
    "overlap_equation_gauge_dec27.md": "232e958729f7372077482b5c6c944956b7b68348",
    "overlap_equation_hits_dec27.md": "aaa6602a288cf37a07038f4ee8e9718a9e2f71b0",
    "overlap_equation_measured_force_dec27.md": "a029db5a1e91d5e5e0e2a22cd24940dbf71c6840",
    "overlap_equation_odd_dec27.md": "eb2617f87a52fc28c5c80def4ffeed5c94dbc218",
    "overlap_equation_probes_dec27.md": "2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b",
    "overlap_equation_suffix_dec27.md": "5fa8743df1527e46395b40f01ea808a230f12692",
    "overlap_equation_surface_dec27.md": "dec8a4358d5bcbaa4e84778b59b14ddf8fda793e",
    "overlap_fields_all_dimensions_dec25.md": "62a24320746e84e9a011578754baed6f9886bbbd",
    "overlap_gap_ward_ordered_dec27.md": "b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95",
    "overlap_gram_buffer_dec25.md": "14c4ebce9b5a33ac1f97f09c6948b71512718cbf",
    "overlap_joint_covariance_evaluation_dec27.md": "b05723c06ecd352845b0eed53e1d945ec387f16e",
    "overlap_joint_schedule_contacts_dec26.md": "24bc7c181e95df09246f538a18e4f703027665f6",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_joint_schedule_local_dec26.md": "b2fa9955f2a05b98345fa2e6112b989148dfae21",
    "overlap_joint_schedule_passage_dec26.md": "38643b7d3b4d7afff33f193983795526fad3569c",
    "overlap_joint_schedule_sewing_dec26.md": "599d8226d8e7f5990d673531c3631825515b9c8b",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_joint_schedule_volume_dec26.md": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "overlap_marked_identity_dec26.md": "42e7bd87deb31f5a72dc61563e70c0e81b69614a",
    "overlap_microscopic_marks_block_dec26.md": "c59bd402aae03b0d063e9504350be1bb5e587fdd",
    "overlap_microscopic_marks_graph_dec26.md": "634e9b24acb79b9589793c1cc9b97306c9a27d8e",
    "overlap_microscopic_marks_paired_dec26.md": "ab01574607e252b655977924dda45d43c00c6ace",
    "overlap_microscopic_marks_passage_dec26.md": "a77fcfe5a7fd0940fa4e20453389234f87b0aa31",
    "overlap_microscopic_marks_paths_dec26.md": "81a2c532adc7f1fc7f9876c390b4c3911c732cd9",
    "overlap_mixed_family_dec25.md": "5f0685ba0bccbb970885783c60819db6a08d3579",
    "overlap_mixed_saturation_dec25.md": "1972710290d70692250ab243de52412510168aec",
    "overlap_occupied_rotation_dec24.md": "9b74dea22bc3b6cf0aa8807c834afbf127780494",
    "overlap_occupied_startup_dec24.md": "71c4234fcddd2237c65bbe7ace0651e1700e4e4d",
    "overlap_occupied_words_dec24.md": "72170af7001bbbb355ebe1409d7f09eb4df5b1f1",
    "overlap_order_marks_dec26.md": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_original_current_events_dec27.md": "066f39f36f9cdcb43d754ad9b3caa4b87225b948",
    "overlap_original_current_hybrid_dec27.md": "447ccfffabbbf4103f96167ce1f398de064e2c30",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_original_current_prescription_dec27.md": "ead8c229f462735691838a261f357c34e3747886",
    "overlap_original_current_ward_dec27.md": "5ebe06f7204ec638758fd011d6a364b08e2ecc68",
    "overlap_physical_current_deletions_dec26.md": "edab90a8a9682744de1942fb76ac6a3278f9a0cc",
    "overlap_regulator_support_dec27.md": "23f311b25a13055655190bd1f424938a5f5b4290",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_schedule_breaking_dec26.md": "0992360b2935d173f30409d694a615f25f76e188",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_field_equations_dec26.md": "674823e519b703f01a1f50f78ac91f3258a65b38",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_reconstruction_dec27.md": "94ec11c2a3d12f450459dac3bf0fd047211d0eaa",
    "overlap_schedule_reflection_dec26.md": "beb174559c379ad9e4ffc9b8e89671e49aeee1ba",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_supercurrent_separated_dec25.md": "c7243f773b7215c5e43a3654569860108ad099b8",
    "overlap_variation_collar_dec27.md": "30afa9221d0039ece64f9da0b28b25cc7f932016",
    "overlap_variation_output_dec27.md": "797288575d8246151fb0da4e30a300594f51e840",
    "uv20_exact_blocking.md": "f1c9be16f985bef85869c7c86f04981537aa3ca4",
    "ward20_current_and_defect.md": "b329e53892664337843c780a5750c964309e57af",
}
COUNT = Counter()


def check(name, fact, *data):
    if not fact:
        raise AssertionError((name, *data))
    COUNT[name] += 1


def inputs():
    for name, pin in PINS.items():
        data = (Path(__file__).resolve().parent / name).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin)
        if name in ROOTS:
            refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data.decode())
            check("nonempty references", bool(refs))
            for source, blob in refs:
                check("article pins", PINS[source] == blob, source)


def parity(seq):
    return (-1)**sum(a > b for i, a in enumerate(seq) for b in seq[i+1:])


def exterior(seq):
    return 0 if len(seq) != len(set(seq)) else parity(seq)


def minus_one_powers():
    # Move physical sources to the left of the shifted coefficients,
    # keeping the noncommuting equations in the prescribed order.
    for k in (1, 2, 3):
        for e in product(range(4), repeat=k):
            for perm in permutations(range(k)):
                seq = tuple(v for j in perm for v in (j, 3+e[j]))
                check("shifted exterior polynomial",
                      exterior(seq) == (-1)**(k*(k-1)//2)*exterior(e), seq)
    for sigma in permutations(range(3)):
        check("source to field on three hits",
              -parity(tuple(v for j in sigma for v in (j, 3+j))) == 1)
    # Reordering mixed odd forms transposes the constant skew pairing.
    for n in range(1, 7):
        for m in range(7):
            seq = [*range(n, n+m), *range(n)]
            check("block sign", parity(seq) == (-1)**(n*m))


def car():
    # Matrix element against every possible ket. The reference bra is
    # the zero-occupation vector for these four centered annihilators.
    n = 4
    modes = range(n)
    ci = Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                 [0, 0, 0, -1], [0, 0, 1, 0]])
    A = Matrix([[0, 1, 2, 5], [-1, 0, -3, 7],
                [-2, 3, 0, -6], [-5, -7, 6, 0]])
    D = ci*A                         # derivative of D
    B = D*ci
    check("two skew forms", A.T == -A and B.T == -B and A*ci == D.T)
    Ci, a, d, b = [list(map(int, R)) for R in (ci, A, D, B)]
    trace = int(D.trace())

    @lru_cache(None)
    def bra(word):
        state, sign = 0, 1
        for k in word:
            bit = 1 << k
            if state & bit:
                return 0, 0
            sign *= (-1)**((state & (bit-1)).bit_count())
            state |= bit
        return state, sign

    def add(u, word, coef):
        state, sign = bra(word)
        u[state] += coef*sign

    def raw(u, i):
        # Apply lambda_i to the right of a row vector.
        v = [0]*(1 << n)
        for state, z in enumerate(u):
            if not z:
                continue
            for k in modes:
                bit = 1 << k
                fac = -Ci[n*i+k] if state & bit else int(i == k)
                v[state ^ bit] += z*fac*(-1)**((state & (bit-1)).bit_count())
        return v

    active = 0
    for i in modes:
        for j in modes:
            pair = [0]*n
            for k, l in product(modes, repeat=2):
                pair[l] += a[n*k+l]*Ci[n*i+k]
                pair[k] -= a[n*k+l]*Ci[n*i+l]
                pair[i] += a[n*k+l]*Ci[n*k+l]
            check("cubic center at a free letter",
                  pair[j] == 2*d[n*i+j] - trace*int(i == j))
        for size in range(6):
            for w in product(modes, repeat=size):
                u = [0]*(1 << n)
                add(u, (i,)+w, 1)
                # Twice the unscaled gauge identity in operator order.
                lhs = [0]*(1 << n)
                for j in modes:
                    row = raw(u, j)
                    for k in modes:
                        if a[n*j+k]:
                            v = raw(row, k)
                            lhs = [z-a[n*j+k]*t for z, t in zip(lhs, v)]
                rhs = [0]*(1 << n)
                add(rhs, (i,)+w, trace)
                for j in modes:
                    add(rhs, (j,)+w, -2*d[n*i+j])
                    for k in modes:
                        add(rhs, (i, j, k)+w, -a[n*j+k])
                for t, j in enumerate(w):
                    rest = w[:t]+w[t+1:]
                    sign = (-1)**t
                    for k in modes:
                        add(rhs, (i, k)+rest, -2*sign*d[n*j+k])
                    add(rhs, rest, -2*sign*b[n*i+j])
                cross = [0]*(1 << n)
                for r, s in combinations(range(size), 2):
                    rest = w[:r]+w[r+1:s]+w[s+1:]
                    add(cross, (i,)+rest, 2*(-1)**(r+s)*b[n*w[r]+w[s]])
                check("gauge identity on all kets",
                      lhs == [v+q for v, q in zip(rhs, cross)], i, w)
                active += int(lhs != rhs)
    check("necessary two-deletion term", active > 0)


def endpoint():
    # P_j(2x-1) = sum_l (-1)^(j-l) binom(j,l) binom(j+l,l) x^l.
    for K in range(1, 49):
        coeff = [sum((2*j+1)*(-1)**l*comb(j, l)*comb(j+l, l)
                     for j in range(l, K)) for l in range(K)]
        check("endpoint bound attained", coeff[0] == K*K)
        for t in range(K+1):
            value = sum(F(c, j+t+1) for j, c in enumerate(coeff))
            if t < K:
                check("endpoint reproduction", value == int(t == 0))
            else:
                check("first remainder", value == (-1)**(K+1)*F(1, comb(2*K, K)))
    # Independent series and labeled partition calculation on exp(f).
    for seed in range(1, 8):
        order = 19
        f = [0]+[(-1)**j*(j+seed)**2 for j in range(1, order+1)]
        g = [1]
        for k in range(1, order+1):
            g.append(sum(comb(k-1, j-1)*f[j]*g[k-j] for j in range(1, k+1)))
        p = [F(1)]+[F(0)]*order
        z = p[:]
        for r in range(1, order+1):
            p = [sum(p[k-j]*F(f[j], r*factorial(j)) for j in range(1, k+1))
                 for k in range(order+1)]
            z = [a+b for a, b in zip(z, p)]
        for k in range(order+1):
            check("same-link partition", z[k]*factorial(k) == g[k])



def haar():
    # Unit quaternions, including orientation. An even spherical
    # moment in R^4 has denominator 4*6*...*(4+2k-2).
    def oddprod(t):
        return prod(range(1, t, 2))

    def moment(terms):
        val = F(0)
        for chosen in product(*terms):
            deg = Counter(k for a, b, c in chosen for k in (a, b))
            if all(v % 2 == 0 for v in deg.values()):
                val += F(prod(c for a, b, c in chosen)*prod(oddprod(v) for v in deg.values()),
                         prod(range(4, 4+2*len(chosen), 2)))
        return val

    colors = range(3)
    rot = []
    for i, j in product(colors, repeat=2):
        if i == j:
            rot.append([(k, k, 1 if k in (0, i+1) else -1) for k in range(4)])
        else:
            k = 3-i-j
            rot.append([(i+1, j+1, 2), (0, k+1, -2*parity((i, j, k)))])
    for r in (1, 2, 3):
        for rows, cols in product(product(colors, repeat=r), repeat=2):
            z = moment([rot[3*i+j] for i, j in zip(rows, cols)])
            expected = (F(0) if r == 1 else F(int(len(set(rows)) == len(set(cols)) == 1), 3)
                        if r == 2 else F(exterior(rows)*exterior(cols), 6))
            check("SU(2) Haar order "+str(r), z == expected, rows, cols)

    def conj(x):
        return (x[0], -x[1], -x[2], -x[3])

    def mult(x, y):
        a, b, c, d = x
        t, u, v, w = y
        return (a*t-b*u-c*v-d*w, a*u+b*t+c*w-d*v,
                a*v+c*t+d*u-b*w, a*w+d*t+b*v-c*u)

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def unit(v):
        s = dot(v, v)
        return (F(1-s, 1+s), *(F(2*a, 1+s) for a in v))

    def project(link, center, cos_s, sin_s, cos_a, sin_a):
        return tuple(cos_a*v + sin_a*(x-cos_s*v)/sin_s for x, v in zip(link, center))

    for t in (1, 2, 3, 7):
        r = 2*t
        ca, sa, cs, ss = F(100-t*t, 100+t*t), F(20*t, 100+t*t), F(100-r*r, 100+r*r), F(20*r, 100+r*r)
        for u in product((-1, 0, 1), repeat=3):
            center = unit(u)
            for sign in (-1, 1):
                axis = (0, sign, 0, 0)
                acted = mult(center, axis)
                link = tuple(cs*x+ss*y for x, y in zip(center, acted))
                z = project(link, center, cs, ss, ca, sa)
                check("radial projection", dot(z, z) == 1 and dot(z, center) == ca)
                check("SU(2) reversal", conj(z) == project(conj(link), conj(center), cs, ss, ca, sa))
                left, right = unit((2, t, -1)), unit((1, 2, sign))
                def frame(x):
                    return mult(mult(left, x), right)
                check("site rotations", frame(z) == project(frame(link), frame(center), cs, ss, ca, sa))
                for e in ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
                    transported = mult(z, mult(e, conj(z)))
                    check("projected backward tangent", mult(transported, z) == mult(z, e))
                    check("normal on reversed link", dot(mult(z, e), center) ==
                          -dot(mult(e, conj(z)), conj(center)))


def paths():
    def runs(site, width, axes):
        start = [k-k % width for k in site]
        yield tuple(start)
        while width > 1:
            width //= 3
            for i in axes:
                for _ in range(site[i]//width % 3 * width):
                    start[i] += 1
                    yield tuple(start)
        if tuple(start) != site:
            raise AssertionError("lost endpoint")

    seen, high = {}, 0
    for dim, side, axes in ((2, 81, (0, 1)), (3, 9, (2, 0, 1)),
                            (4, 9, (0, 2, 3, 1))):
        parent = {}
        for z in product(range(side), repeat=dim):
            path = tuple(runs(z, side, axes))
            previous = path[-2] if len(path) > 1 else None
            check("common parent", z not in parent or parent[z] == previous)
            for x, y in zip(path, path[1:]):
                if parent.setdefault(y, x) != x:
                    raise AssertionError(("rejoined path", x, y, z))
            check("monotone lift", sum(z) == len(path)-1)
            low = min(side, 9)
            tail = tuple(runs(z, low, axes))
            check("nested cells", path[-len(tail):] == tail)
            for length in range(1, min(8, len(path))):
                direction = tuple(z[j]-path[-1-length][j] for j in range(dim))
                last = path[-1-length:]
                edges = tuple(next(i for i in range(dim) if x[i] != y[i])
                              for x, y in zip(last, last[1:]))
                idx = (dim, tuple(i % low for i in z), direction)
                check("suffix after a carry", seen.setdefault(idx, edges) == edges)
                extra = length-len(tail)+1
                if extra > 0:
                    high += 1
                    check("partial upper run", len(set(edges[:extra])) == 1)
        check("no rejoin", len(parent) == side**dim-1)
    check("upper runs exercised", high > 0)
    # Test the strict forward end argument with a split periodic cut.
    for k in range(1, 6):
        period = 43*k+1
        for endpoint in range(k, period):
            for back in range(1, k+1):
                bond = endpoint-back
                for cut in (bond+1, period, min(period, bond+12*k)):
                    if min(abs(cut-endpoint), period-abs(cut-endpoint)) <= 10*k:
                        continue
                    check("unused forward interval", bond < endpoint and endpoint+k <= cut)


def counts():
    half, eps = F(1, 2), F(1, 10**9)
    check("number of conditional boxes", F(1, 5)+1 < F(4, 3))
    check("short cover", F(4, 3)-F(2, 5) == F(14, 15) < 1)
    check("pure coordinate hit", F(1, 5)+(3-2*eps)/32-(3-eps)/2 < 0)
    check("late odd stop", F(1, 5)+(3-2*eps)/32-2*(3-eps) < 0)
    check("mixed forcing", (3-eps)-1 > 0)
    for n in range(1, 16, 2):
        for mask in range(1 << n):
            k = mask.bit_count()
            check("charged pair survives", (2*k % 4)+(2*(n-k) % 4) == 2)
    for m in range(1, 41):
        base = F(m, 2)+m % 2
        for d in range(m+1):
            for cycles in range((m-d)//2+1):
                if not cycles and d != m:
                    continue
                exponent = F(5*m, 2)-d-4*cycles
                check("deletions and cycles", exponent >= base)
                check("two cycle equality", exponent != 1 or (m, d, cycles) == (2, 0, 1))
        for out in range(m+1):
            if m > 2 or out:
                check("far gauge row", base+3*half*out-3*half >= half)
            if (m, out) != (2, 0):
                check("untouched force", base+3*half*out-1 >= half)
            for nrow in (1, 3):
                for k in range(1, min(m-out, nrow)+1):
                    for p in range(k+1):
                        power = base+3*half*out-p-half
                        if p == 3:
                            check("three incidences", nrow == k == 3 and 3*F(3, 2)-half-4 == 0)
                            continue
                        if p == m == 2:
                            check("translated odd average", nrow-k == 1 and power+3*half == 0)
                            continue
                        if m == p == 1:
                            power = F(3, 2)-half-F(1, 4)
                        if (p, m) in ((1, 2), (2, 4)) and out == 0:
                            check("odd slot count", (nrow+m-2*k) % 2 == 1)
                            power += 3*half-F(1, 10**6)
                        if (p, m, out) == (2, 3, 0):
                            near = 3+5*half-half-4
                            power = near if k == 3 else min(near-F(4, 8), 2*(3*half-eps)/8)
                        check("one and two incidences", power >= F(1, 3), nrow, k, p, m, out)
    check("exceptional single endpoint", 5*half-F(1, 4)-3*half == F(3, 4))
    check("different cells", 5-3-3*half == half)
    check("after removing graph", 5-4-half == half)
    check("before removing graph", 5-4-3*half < 0)
    check("first step cost of two physical rows", 2*half-1 == 0)
    check("suffix degree gain", 5-4-1 == 0)
    check("three-slot critical power", 9*half-half-4 == 0)



def ordered_mixing():
    for z in range(1, 15):
        v = Matrix([z, -2, 1, 3, z-3])
        c = v
        basis = eye(5)
        unlift = eye(5)
        wrong = eye(5)
        bare = v
        for j in range(1, 8):
            action = eye(5)
            action[j % 5, (j+1) % 5] = 1+z*j
            action[(j+2) % 5, j % 5] = -3
            action = action/(1+j)
            shift = Matrix([z-j, z, j, j**2, 1])/(2*z+j)
            c = action*c+shift
            basis = action*basis
            unlift = unlift*action.inv()
            wrong = action.inv()*wrong
            bare = bare+unlift*shift
            check("regenerated readings", c == basis*bare and unlift*c == bare)
            if j > 1:
                check("reversed matrix control", wrong != unlift)
            w = Matrix([j, z, 1, j-z, j+z])/(j+z+2)
            b = eye(5)
            b[:, 4] = w
            k = c[4]/w[4]
            remainder = c-w*k
            check("one force four stencils", remainder[4] == 0 and b*Matrix([*remainder[:4], k]) == c)
            check("same derivative units", (unlift*basis == eye(5)) and w[4] >= Rational(1, 2))
    for n in range(1, 43):
        rows = [(F(2*j-n, 171*n), F(j*j-n, 192*n), F(j+n, 63*n)) for j in range(1, 7)]
        q = 1+sum(e for e, x, u in rows)
        p1 = 1+sum(x for e, x, u in rows)
        p2 = sum(u for e, x, u in rows)
        r = 1/(p1-p2/2)
        sharp = [e/q-r*(x-u/2) for e, x, u in rows]
        flat = [e/q-u/p2 for e, x, u in rows]
        check("sum on gamma complement", sum(sharp) == r-1/q)
        check("sum on gamma trace", sum(flat) == -1/q)
        check("equation coefficient", 1-sum(e/q for e, x, u in rows) == 1/q)
        E1, E2, Q, O1 = n*n, n+4, 7*n-3, 2*n-3
        value = E1-E2-O1-sum(e/q for e, x, u in rows)*E1-Q
        change = E1/q-E2-Q
        check("unchanged link velocity", value-change == -O1)
        check("triple sign control", value-(change+2*Q) != -O1)


def tests_on_profiles():
    active = 0
    for width in (3, 5, 7, 10):
        def far(k):
            return F(max(0, min(width, abs(k)-width)), width)
        for center, x, power in product(range(-4, 5), range(-21, 22), range(4)):
            def delta(f):
                return F(f(x+1)-f(x-1), 2)
            def test(k):
                return (2+k)**power
            def factor(k):
                return far(k-center)*far(k-2)
            def surviving(k):
                return factor(k)*test(k)
            def close(k):
                return (1-factor(k))*test(k)
            error = delta(surviving)-factor(x)*delta(test)
            formula = ((factor(x+1)-factor(x))*test(x+1) -
                       (factor(x-1)-factor(x))*test(x-1))/2
            check("centered difference on the cut", error == formula)
            check("close profile support", delta(test)-delta(surviving) == delta(close))
            if error:
                active += 1
                check("commutator support",
                      any(width-1 <= abs(x-c) <= 2*width+1 for c in (center, 2)))
            for r in (F(1, 2), F(5, 3)):
                exact = r*delta(test)
                a, v = 5*test(x)+r*delta(surviving), 5*test(x)
                check("finite Ward completion", exact+a-v-r*delta(surviving) == exact)
    check("commutator activated", active > 0)


ROOTS = [
    "overlap_equation_probes_dec27.md",
    "overlap_equation_suffix_dec27.md",
    "overlap_equation_cells_dec27.md",
    "overlap_equation_measured_force_dec27.md",
    "overlap_equation_odd_dec27.md",
    "overlap_equation_hits_dec27.md",
    "overlap_equation_surface_dec27.md",
    "overlap_equation_gauge_dec27.md",
    "overlap_equation_application_dec27.md"
]


if __name__ == "__main__":
    for test in (inputs, minus_one_powers, car, endpoint, haar, paths, counts,
                 ordered_mixing, tests_on_profiles):
        test()
    for key, count in sorted(COUNT.items()):
        print(f"{key}: {count}")
    print(f"PASS {sum(COUNT.values())} exact finite checks in {len(COUNT)} groups")
    print("The limiting estimates require the analytic arguments.")
