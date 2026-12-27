#!/usr/bin/env python3
"""Exact finite controls for the two fluxes and the measured Ward rows.

Run with python3 -I -B -W error and SymPy 1.14. The arithmetic and finite
examples below test identities. They cannot certify estimates on the fitted
measure, cutoff or period limits, or any spectral or grading assertion.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re

from sympy import I, Matrix, Rational, diag, eye, simplify, symbols, zeros


PINS = {
    "overlap_absolute_affine_dec27.md": "19657718ceda0f542cd72a61de23152f1ac0c417",
    "overlap_absolute_enclosure_dec27.md": "b4239dd7c218e74b7089b2e4cbd1232c3a1701a9",
    "overlap_absolute_incidence_dec27.md": "e70debad426b8097ac39889fa02a54cab85f3ee5",
    "overlap_absolute_modulus_dec27.md": "64b90e0074fa9b9a9a95203aedb9696c237441f2",
    "overlap_absolute_vectors_dec27.md": "b96aca39e44a0c2464a182a26b1a718ab8ea6b2c",
    "overlap_absolute_ward_dec27.md": "b32307c546a36d3abd8fbba5aa6858bae6acee8d",
    "overlap_complete_breaking_dec26.md": "5a929d45142dc5b2042a37236fb186f63c0bc7cb",
    "overlap_composite_contacts_dec25.md": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_composite_step_dec25.md": "00e1f47fca40616f1b903db9a731aa1e24dd7e00",
    "overlap_current_comparison_matching_dec26.md": "9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1",
    "overlap_current_comparison_window_dec26.md": "30e69f27b1122fcdf20d753172373db4d7d575d8",
    "overlap_current_phase_dec25.md": "74ff4c73469dbef9ecc1b11e5e54a8da1c763000",
    "overlap_dimension_four_batches_dec27.md": "ba74552ecbb592d43686ca57ebbec53f13af80ee",
    "overlap_division_connected_dec24.md": "410a60374454c009fc491f795d845805283f7f17",
    "overlap_equation_application_dec27.md": "dec450381688d2fd4f7a8bd12cf6a28cea29098d",
    "overlap_equation_cells_dec27.md": "af4875a1a1c794cbd60fcc41e5de0e926ca04fb3",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_gauge_dec27.md": "232e958729f7372077482b5c6c944956b7b68348",
    "overlap_equation_hits_dec27.md": "aaa6602a288cf37a07038f4ee8e9718a9e2f71b0",
    "overlap_equation_probes_dec27.md": "2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b",
    "overlap_equation_surface_dec27.md": "dec8a4358d5bcbaa4e84778b59b14ddf8fda793e",
    "overlap_fields_all_dimensions_dec25.md": "62a24320746e84e9a011578754baed6f9886bbbd",
    "overlap_full_action_selection_dec26.md": "c47c278f5e4a4b6394f08b686e5bd419a4420732",
    "overlap_gap_ward_ordered_dec27.md": "b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_joint_schedule_volume_dec26.md": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "overlap_occupied_ends_dec24.md": "3c27ff60b3809220492baf75556549295d15ff1b",
    "overlap_occupied_rotation_dec24.md": "9b74dea22bc3b6cf0aa8807c834afbf127780494",
    "overlap_occupied_words_dec24.md": "72170af7001bbbb355ebe1409d7f09eb4df5b1f1",
    "overlap_order_marks_dec26.md": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_original_current_events_dec27.md": "066f39f36f9cdcb43d754ad9b3caa4b87225b948",
    "overlap_original_current_hybrid_dec27.md": "447ccfffabbbf4103f96167ce1f398de064e2c30",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_original_current_prescription_dec27.md": "ead8c229f462735691838a261f357c34e3747886",
    "overlap_original_current_ward_dec27.md": "5ebe06f7204ec638758fd011d6a364b08e2ecc68",
    "overlap_physical_charges_dec25.md": "3748d6370edb846beba2f360eb611057151418b2",
    "overlap_physical_current_deletions_dec26.md": "edab90a8a9682744de1942fb76ac6a3278f9a0cc",
    "overlap_physical_current_line_dec26.md": "033ce6d20691f5d7dcf0cb69eda3142b63755f15",
    "overlap_physical_current_normalization_dec26.md": "fde0603d4a872a79d59330396ea202445539385f",
    "overlap_physical_current_rank_dec26.md": "680870b84f434651c43bf73965bf221847f8dded",
    "overlap_regulator_contact_dec27.md": "0ffe727ea77ee197c1e3dd19444332640ebde5b7",
    "overlap_regulator_support_dec27.md": "23f311b25a13055655190bd1f424938a5f5b4290",
    "overlap_regulator_trace_dec27.md": "ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_running_witness_dec25.md": "fc25eb5e0e1942bc56f8295f3e91f6762e24fed1",
    "overlap_schedule_bands_dec26.md": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_breaking_dec26.md": "0992360b2935d173f30409d694a615f25f76e188",
    "overlap_schedule_charge_equivariance_dec27.md": "774f7d196de902755b396a1c8f978bb5ead849b0",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_field_equations_dec26.md": "674823e519b703f01a1f50f78ac91f3258a65b38",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_pair_contact_dec27.md": "4dbf7a9d6d18680eb6120b44600230a80212d871",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_reflection_dec26.md": "beb174559c379ad9e4ffc9b8e89671e49aeee1ba",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_supercurrent_separated_dec25.md": "c7243f773b7215c5e43a3654569860108ad099b8",
    "ward20_current_and_defect.md": "b329e53892664337843c780a5750c964309e57af",
}

COUNT = Counter()
AXES = tuple(range(4))


def check(key, test):
    if not test:
        raise AssertionError(key)
    COUNT[key] += 1


def inputs():
    for name, pin in PINS.items():
        path = Path(__file__).resolve().parent / name
        data = path.read_bytes()
        check("file pins", sha1(b"blob %d\0" % len(data)+data).hexdigest() == pin)
        if name.startswith("overlap_absolute_") and "_review_" not in name:
            refs = re.findall(r"^\* \[[^]]+\]\(([^)]+)\)\s+\*\*([0-9a-f]{40})\*\*",
                              data.decode(), re.M)
            check("complete list of cited blobs", len(refs) > 10 and len(refs) == data.count(b"\n* ["))
            for target, expected in refs:
                check("cited blob in proof", PINS[target] == expected)


def shift(x, mu, sign=1):
    return tuple(a+sign*int(k == mu) for k, a in enumerate(x))


def clover(x, mu, nu):
    p, q = mu+1, nu+1
    for word in ((p, q, -p, -q), (q, -p, -q, p),
                 (-p, -q, p, q), (-q, p, q, -p)):
        y = x
        row = []
        for letter in word:
            direction, sign = abs(letter)-1, 1 if letter > 0 else -1
            z = shift(y, direction, sign)
            row.append((y if sign > 0 else z, direction, sign))
            y = z
        check("closed circulation", y == x)
        yield row


def circulations():
    # Keep both link placements and U minus its inverse. Probe all affine
    # link velocities and every constant component in every ordered plane.
    for x in ((0,)*4, (3, -5, 1, 9), (-6, 2, -7, 5)):
        for mu, nu in permutations(AXES, 2):
            loops = tuple(clover(x, mu, nu))
            for direction, slope in product(AXES, AXES+(-1,)):
                def val(z):
                    return z[slope] if slope >= 0 else 1

                values = [sum(s*(val(y)+val(shift(y, r))) for y, r, s in loop
                              if r == direction) for loop in loops]
                expected = 2*(int((slope, direction) == (mu, nu))
                              - int((slope, direction) == (nu, mu)))
                for v in values:
                    check("two link hits per loop", v == expected)
                check("four clover loops", Q(2*sum(values), 8) == expected)
                if expected:
                    check("detect missing link or inverse", Q(sum(values), 8) != expected)


def cell_covariance():
    # A non-translation-invariant fine covariance, simultaneous period L.
    # Each row of the potential is a linear combination of independent noises.
    # Site sums are over the cover for the unanchored vertex. Only matching
    # noise coefficients contribute. Include six sites on each side.
    origin = (0, 0)
    plaq = [entry for loop in clover(origin, 0, 1) for entry in loop]
    loop = plaq[:4]
    diff = [(shift(pos, 0), axis, c) for pos, axis, c in loop]
    diff += [(pos, axis, -c) for pos, axis, c in loop]
    for L, idx in product((3, 5, 7, 9), range(3)):
        lo = (idx-1, 1-2*idx)
        cell = list(product(*(range(r, r+L) for r in lo)))
        cover = list(product(*(range(r-6, r+L+6) for r in lo)))

        def lifted(vertex, stencil, mode):
            u = Counter()
            for offset, axis, c in stencil:
                x = (vertex[0]+offset[0], vertex[1]+offset[1])
                z = (x[0] % L, x[1] % L)
                if mode == 0:
                    weight = 1
                elif mode <= 2:
                    weight = vertex[mode-1]
                else:
                    weight = vertex[mode-3]+axis-2*offset[mode-3]
                # Two outgoing arrows, with a periodic nonconstant weight.
                u[x] += c*weight*(1+z[0]**2+z[1]*(axis+3))
                u[shift(x, axis)] += c*weight*(2-z[1]+4*z[0]*axis)
            return u

        for a, b in ((plaq, plaq), (diff, plaq), (plaq, diff)):
            for axis in (0, 1):
                check("zero constant link sum", sum(c for _, k, c in a if k == axis) == 0)
            detected = False
            for ma, mb in [(0, 0)]+[(i, 0) for i in range(1, 5)]+[(0, i) for i in range(1, 5)]:
                total = Counter()
                for z in cover:
                    total.update(lifted(z, b, mb))
                local = [sum(v*total[k] for k, v in lifted(o, a, ma).items()) for o in cell]
                check("lifted first moment over a cell", sum(local) == 0)
                detected |= any(local)
                if mb == 0:
                    check("unmoved second vertex", not any(local))
            # A difference can annihilate one first moment independently.
            if b == plaq:
                check("incomplete cell need not cancel", detected)


def matrices():
    sigma = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1)]
    gamma = [zeros(2).row_join(-I*s).col_join((I*s).row_join(zeros(2))) for s in sigma]
    gamma.append(zeros(2).row_join(eye(2)).col_join(eye(2).row_join(zeros(2))))
    chirality = prod(gamma, start=eye(4))
    C = -diag(I*sigma[1], I*sigma[1])*chirality
    check("donor signs", C.T == -C and C*C == -eye(4) and chirality == diag(1, 1, -1, -1))
    for mu, nu in product(AXES, repeat=2):
        check("Euclidean Clifford",
              gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == 2*int(mu == nu)*eye(4))
    return gamma, C


def charged_columns():
    gamma, C = matrices()
    G = {(m, n): (gamma[m]*gamma[n]-gamma[n]*gamma[m])/2
         for m, n in product(AXES, repeat=2)}
    times = [g*C.inv() for g in gamma]
    frame = C*gamma[3]
    for k, g in enumerate(gamma):
        check("symmetric translation matrix", times[k].T == times[k])
        check("reflected phase", g.conjugate()*frame == (-1 if k == 3 else 1)*frame*g)
    ordered = [(0, 1), (2, 3)]
    bases = []
    for own, other in (ordered, ordered[::-1]):
        P = diag(*(int(k in own) for k in AXES))
        left = (C*P-(C*P).T)/2
        check("left deletion of a pair", left == C*P)
        for mu, nu in combinations(AXES, 2):
            F = G[mu, nu]
            for out in (P, eye(4)-P):
                check("first flux and crossed flux",
                      -2*I**2*out*F*C.inv()*left == 2*int(out == P)*F*P)
            check("variation of mass", F*C.inv()*left == F*P)

        # Coordinates d_mu X_s X_b on g, followed by M on a d_mu g.
        labels = list(product(own, own, AXES))
        pairs = list(product(own, other))
        sbp, eom, derivative = zeros(20, 4), zeros(20, 4), zeros(20, 4)
        targets, wanted = zeros(20, 4), zeros(12, 4)
        for m in AXES:
            sbp[16+m, m] = 1
            derivative[16+m, m] = -1
        for r, (s, b, m) in enumerate(labels):
            sbp[r, m] = C[s, b]
            for j, (alpha, dot) in enumerate(pairs):
                # X_alpha (gamma^mu d_mu X)_dot in the reverse letter order.
                eom[r, j] = -int(b == alpha)*gamma[m][dot, s]
                # Circulation of gamma_nu X contributes both lattice placements.
                contact = -sum(G[m, n][alpha, b]*gamma[n][dot, s] for n in AXES)
                targets[r, j] = contact
                check("Fierz with equation kept",
                      contact == 2*times[m][alpha, dot]*C[s, b]-eom[r, j])
                wanted[m, j] = wanted[8+m, j] = 2*times[m][alpha, dot]
                wanted[4+j, j] = -1
        basis = sbp.row_join(eom).row_join(derivative)
        bases.append(basis)
        check("four null and two physical copies per pair", basis.rank() == 12)
        check("equation rows independent of summation by parts",
              sbp.row_join(eom).rank() == 8)
        check("second flux reduced", basis.gauss_jordan_solve(targets)[0] == wanted)
        check("four translation directions", wanted[8:, :].rank() == 4)
        check("cannot omit off-shell term", basis[:, :4].row_join(basis[:, 8:]).row_join(targets).rank() == 12)
    check("six vector copies", diag(*bases).rank() == 24)


def seams():
    # Use independent exterior coordinates for each site, spin and color.
    # The seam sign belongs to the transport. It is reversed on the same bond.
    rot = ((1, 2, 0), (2, 0, 1), (0, 1, 2))
    for n, offset, boundary in product((3, 5, 9, 27), AXES, (-1, 1)):
        test = [r**3+offset*r**2-2*r+3 for r in range(n)]
        row = Counter()

        def wedge(i, j, weight):
            if i != j:
                row[tuple(sorted([i, j]))] += weight if i < j else -weight

        for r in range(n):
            s = (r+1) % n
            sign = boundary if s == 0 else 1
            for i, j in enumerate(rot[(r+offset) % 3]):
                for h, k, orient in ((0, 1, 1), (1, 0, -1)):
                    # Twice the central row from both ends, then the link term.
                    wedge((r, i, h), (s, j, k), sign*orient*test[r])
                    wedge((s, j, h), (r, i, k), -sign*orient*test[s])
                    wedge((r, i, h), (s, j, k), sign*orient*(test[s]-test[r]))
        check("seam with reversed color map", row and not any(row.values()))


def inverse_order():
    # Forward matrices already contain the child sums. Split the propagated
    # contact at every possible step and retain the product order.
    depth = 8
    forward = [Matrix([[i+2, 1, -2], [3, 2*i+7, 0], [1, 0, i+5]]) for i in range(depth)]
    z = [Matrix([k, 7-2*k, k**2+3]) for k in range(depth)]
    c = [None]*depth+[zeros(3, 1)]
    inverse = [None]*depth+[eye(3)]
    for i in reversed(range(depth)):
        c[i] = forward[i]*c[i+1]+z[i]
        inverse[i] = inverse[i+1]*forward[i].inv()
        check("ordered inverse", inverse[i]*prod(forward[i:], start=eye(3)) == eye(3))
    for j in range(depth+1):
        v = -inverse[j]*c[j]-sum((inverse[i]*z[i] for i in range(j)), zeros(3, 1))
        check("all cuts of the recurrence", prod(forward, start=eye(3))*v+c[0] == zeros(3, 1))
        if j+1 < depth:
            check("wrong product fails", prod(reversed(forward[j:]), start=eye(3))*inverse[j] != eye(3))
    eta = Q(1, 100)
    check("pair exponent", Q(-3, 2)+Q(1, 2)+2*eta == -1+2*eta < Q(-1, 2))
    check("inverse tail", Q(-1, 2)+eta < Q(-1, 4))
    check("one-label extraction", -1+2*eta < Q(-1, 20))


def incident_sign():
    # Projection on the ordered three-slot adjoint singlet. The average over
    # proper signed permutations already has the one required invariant here.
    triples = list(product(range(3), repeat=3))
    def sign(p):
        return (-1)**sum(a > b for a, b in combinations(p, 2))

    epsilon = Matrix([sign(t) if len(set(t)) == 3 else 0 for t in triples])
    total = zeros(27)
    order = 0
    for p, flips in product(permutations(range(3)), product((-1, 1), repeat=3)):
        if prod(flips)*sign(p) != 1:
            continue
        order += 1
        for j, t in enumerate(triples):
            i = triples.index(tuple(p[r] for r in t))
            total[i, j] += prod(flips[r] for r in t)
    check("orientation count", order == 24)
    proj = epsilon*epsilon.T/6
    check("singlet projection", total/order == proj)
    check("orthogonal projection", proj.T == proj and proj*proj == proj and proj.rank() == 1)
    for t in permutations(range(3)):
        word = [v for n in t for v in (n, n+3)]
        check("three mixed shifts", sign(word) == -sign(t)**2)
        # Reversing just the cubic relative to a one-slot row changes it by i².
        check("field-order triple", I**2*sign(word) == 1)
    check("net site exponent", 3*Q(3, 2)-4 == Q(1, 2))
    a, d, beta, h, t, Z, k, c = symbols("a d beta h t Z k c", positive=True)
    g2 = 4/(beta-2*c)
    hits = (d/a)**4*(a**Rational(3, 2))**3*Z*g2/(4*h*t)
    check("volume in incidence", simplify(hits-d**4*a**Rational(1, 2)*Z*g2/(4*h*t)) == 0)
    # The symbol k here is the fixed physical modulus |kappa|/sqrt(translation).
    ratio = k*a**Rational(1, 2)*Z/(h*t*beta**Rational(1, 2))
    double = k**2*2*2*a*g2*Z**2/(h*t)**2
    check("two flux coefficients", simplify(double-4*beta*g2*ratio**2) == 0)
    check("bare modulus", simplify(double.subs(c, 0)/ratio**2) == 16)
    check("cubic coefficient", simplify(4*k*beta**Rational(1, 2)*hits/(d**4*ratio)) == beta*g2)
    check("two positive constants", Q(1, 4)*4 == 1 and 16*Q(1, 4)**2 == 1)


def ward():
    # Identities on arbitrary rows before norms. The raw E2+Q is not put to zero.
    q, k, u, v = symbols("q k u v", nonzero=True)
    sharp, trace, G, H, triple, B = symbols("sharp trace G H triple B")
    J = sharp+trace
    r = k/(u-v/2)
    X, Y, e = [list(symbols(f"{s}0:5")) for s in ("X", "Y", "e")]
    X.append(u/k-1-sum(X))
    Y.append(v/k-sum(Y))
    e.append(q-1-sum(e))
    check("equation coefficients", simplify(sum(e)-(q-1)) == 0)
    P = []
    for j in range(6):
        P.append(-r*(X[j]-Y[j]/2)*sharp-k*Y[j]/v*trace)
        original = B-e[j]/q*G-int(j == 5)*triple
        comparison = (e[j]/q-r*(X[j]-Y[j]/2))*sharp+(e[j]/q-k*Y[j]/v)*trace
        delta = original-comparison
        check("six remainders", simplify(delta-(B-P[j]-int(j == 5)*triple-e[j]/q*(G+J))) == 0)
    correction = G/q-H-triple+J/q
    check("restore unmodified row", simplify(q*(correction+H+triple)-H-J-(G-H)) == 0)
    check("trace once", simplify(sum(P)+J-r*sharp) == 0)
    check("sum of flat weights", simplify(k*sum(Y)/v) == 1)
    # Equation and current separately obey the same central event operation.
    # Crossing a spin seam changes the field and the test by the same sign.
    for n, orientation in product((3, 5, 9, 27), (1, -1)):
        f = [Q(r*r+r+2, n+1) for r in range(n)]
        event = [Q((3*r+1) % 7, 7) for r in range(n)]
        cur = [Q(2*r*r-3*r+7, n+3) for r in range(n)]
        def value(row, r):
            return row[r % n]*(orientation if r < 0 or r >= n else 1)
        def gradient(row, r):
            return n*(value(row, r+1)-value(row, r-1))/2
        test = [x*y for x, y in zip(f, event)]
        for r in range(n):
            diff = gradient(test, r)-event[r]*gradient(f, r)
            extra = n*sum(s*(event[(r+s) % n]-event[r])*value(f, r+s) for s in (-1, 1))/2
            check("central event factor", diff == extra)
        lhs = sum(gradient(test, r)*cur[r] for r in range(n))
        rhs = -sum(test[r]*gradient(cur, r) for r in range(n))
        check("exact cancellation on restricted test", lhs == rhs)
        check("detect omitted difference", lhs != sum(event[r]*gradient(f, r)*cur[r] for r in range(n)))


def main():
    for case in (inputs, circulations, cell_covariance, charged_columns, seams,
                 inverse_order, incident_sign, ward):
        case()
    for key, n in sorted(COUNT.items()):
        print(f"PASS {key} {n}")
    print(f"PASS {sum(COUNT.values())} checks in {len(COUNT)} groups with {len(PINS)} file pins")


if __name__ == "__main__":
    main()
