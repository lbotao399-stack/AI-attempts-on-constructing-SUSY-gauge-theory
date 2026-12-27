#!/usr/bin/env python3
"""Finite checks for the equation coefficients, contact prescription and curvature.

Python 3, SymPy. All arithmetic is exact. No finite check proves an
analytic bound, uniformity in the cutoff, or a continuum statement.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from sympy import I, Matrix, Rational, cancel, diag, eye, symbols, zeros


PINS = {
    "overlap_channel_jets_dec27.md": "f532d69f290cbbb67c71d1d9fc28090c45821dc8",
    "overlap_channel_regular_dec27.md": "6393df347b18e59c4a1f82137f14bf22df8dbb6d",
    "overlap_channel_rough_dec27.md": "b6916fe451b79e9b3055ce184e9b7e9196dbba6a",
    "overlap_channel_step_dec27.md": "328d10ad20e7a524510b4b4fa05ad884f96c83eb",
    "overlap_channel_transport_dec27.md": "02fd3ce9e20f27a6548e8d090100dced22ef2bc2",
    "overlap_complete_breaking_dec26.md": "5a929d45142dc5b2042a37236fb186f63c0bc7cb",
    "overlap_composite_contacts_dec25.md": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_curvature_projection_dec27.md": "dc0b08dd826d19f136e698d31c973742f24b7e44",
    "overlap_division_birth_dec25.md": "170603305e81144c98941902622042c53fb9ad61",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_contacts_dec27.md": "6cedeb16068724934f00b64d74d5d7a1912d32c1",
    "overlap_equation_curvature_dec27.md": "0e836e7dd081b9be914b7d5d1250124e2c7264eb",
    "overlap_equation_window_dec27.md": "68bcb84064acff90227f226287d6f6ce0a05efb7",
    "overlap_fields_all_dimensions_dec25.md": "62a24320746e84e9a011578754baed6f9886bbbd",
    "overlap_gluino_rank_dec27.md": "76b427dfbee7982027d47cee8a6b7d04c1da9512",
    "overlap_joint_covariance_evaluation_dec27.md": "b05723c06ecd352845b0eed53e1d945ec387f16e",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_joint_schedule_sewing_dec26.md": "599d8226d8e7f5990d673531c3631825515b9c8b",
    "overlap_joint_schedule_volume_dec26.md": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "overlap_marginal_current_dec27.md": "ded8854379930864d38f6ac3f2b21acf75ce1a54",
    "overlap_order_marks_dec26.md": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_original_current_ward_dec27.md": "5ebe06f7204ec638758fd011d6a364b08e2ecc68",
    "overlap_regulator_jets_dec27.md": "2e87e557dde4e78770cd8285c1c4b6620f25e8f2",
    "overlap_regulator_series_dec27.md": "846a39c71e69c3248e3d7b912c5f57b4b6e2c7f9",
    "overlap_regulator_step_dec27.md": "5cdfc0906422c190f402475b07b9f321b0151269",
    "overlap_regulator_support_dec27.md": "23f311b25a13055655190bd1f424938a5f5b4290",
    "overlap_regulator_trace_dec27.md": "ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_schedule_bands_dec26.md": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_breaking_dec26.md": "0992360b2935d173f30409d694a615f25f76e188",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_field_equations_dec26.md": "674823e519b703f01a1f50f78ac91f3258a65b38",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_null_operators_dec26.md": "bd745e458279910f444eaa5ad59139a968b680b9",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_short_distance_dec26.md": "405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_schedule_translations_dec26.md": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "overlap_supercurrent_separated_dec25.md": "c7243f773b7215c5e43a3654569860108ad099b8",
    "overlap_variation_graph_dec27.md": "ae47b6bfaefde288240025c3576c762f8f9ab318",
    "overlap_variation_incidence_dec27.md": "02ede945f88b2757c5fedf9d1f0454448adda994",
    "overlap_variation_output_dec27.md": "797288575d8246151fb0da4e30a300594f51e840",
    "ward20_current_and_defect.md": "b329e53892664337843c780a5750c964309e57af",
}
COUNT = Counter()


def check(name, fact):
    if not fact:
        raise AssertionError(name)
    COUNT[name] += 1


def inputs():
    for name, pin in PINS.items():
        data = (Path(__file__).resolve().parent / name).read_bytes()
        check("source blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin)


def depths():
    # Test the floor by integer comparisons, including exact powers and
    # their neighbors. The previous ramp need not have this step ratio.
    for root in (4, 5, 8, 11, 13, 16):
        L = root**4
        check("normalized lift", 4*root <= root**2)
        for n, u in product(range(1, 24), (-1, 0, 1)):
            M = L**(3*n) + u
            m = 0
            while L**(3*(m+1)) <= M:
                m += 1
            cut = L**m
            check("last plateau", m == n-int(u < 0) and cut**3 <= M < (L*cut)**3)
            check("physical retained mesh", F(cut, M)**3 <= F(1, M**2))
            check("comparison tail", F(4, root**2)**(12*m)*M <= L**3)
            check("ordinary tail", M**3 <= L**9*cut**9)
            # Iterate the four nonnegative normalized triangular recurrences
            # and the inhomogeneous unread bound in the displayed units.
            c = root+3
            a = [F(j) for j in range(1, 5)]
            b = [F(j) for j in range(1, 5)]
            for j in range(1, 4):
                b[j] += F(4, 3)*c*sum(b[:j])
            h = F(0)
            for step in range(m):
                a = [z/4 + c*sum(a[:j]) for j, z in enumerate(a)]
                h = h/4 + L
                check("zero-reading triangular decay", all(x <= y for x, y in zip(a, b)))
                check("forced unread", h <= F(4*L, 3))
    check("further steps", F(1, 3)/(1-F(1, 3)) == F(1, 2))
    check("coefficient power", -F(9, 10)/3 + F(1, 20) == -F(1, 4))
    check("physical power", -F(1, 4)+F(1, 20) == -F(1, 5))
    check("simultaneous power", -F(2, 3)/20+F(2, 300) < -F(1, 40))
    for k, w in product(range(9), range(-9, 28)):
        weight = F(w, 2)
        check("single incident dimension", weight-F(9, 2)-k+F(1, 2) == weight-4-k)
    for eps in (F(1, 300), F(1, 60), F(1, 20)):
        check("unread power", F(1, 2)+2*eps-F(3, 2) <= -F(1, 20))


def transport():
    for seed in range(1, 12):
        c = Matrix([seed, 1, -2, 4-seed, seed**2])
        exact = c
        matrix = eye(5)
        inv = eye(5)
        wrong = eye(5)
        for m in range(1, 10):
            A = eye(5)
            A[m % 5, (m-1) % 5] = seed+m
            A[(m+2) % 5, m % 5] = 1-seed
            A = A/(m+2)
            z = Matrix([seed-m, m*m, 1, m, seed])/(seed+m)
            c = A*c+z
            matrix = A*matrix
            inv = inv*A.inv()
            wrong = A.inv()*wrong
            exact = exact+inv*z
            check("ordered regeneration", inv*c == exact and matrix*exact == c)
            if m > 1:
                check("noncommuting negative control", wrong != inv)
            # Use distinct data for the physical change of basis.
            w = Matrix([m-seed, seed, m, -m, seed+m])/(m+seed+1)
            basis = eye(5)
            basis[:, 4] = w
            check("physical pivots", basis.det() == w[4] and w[4] >= Rational(1, 2))
            a = c[4]/w[4]
            rest = c-a*w
            check("four remaining directions", rest[4] == 0 and
                  basis*Matrix([*rest[:4], a]) == c)
            Z = Rational(2*seed+1, m+1)
            ar = Rational(1, m+3)
            V = matrix*(Z*w)/ar**4
            check("forward current normalization", ar**4*inv*V == Z*w)


def matching():
    for n in range(1, 38):
        rows = [Matrix([n+j, n*j, j**2, n+2*j, n-3*j])/(256*(n+1)**2)
                for j in range(1, 7)]
        unit = eye(5)[:, 4]
        eq = unit-rows[2]-rows[3]-rows[5]
        check("gauge pivot", eq[4] >= Rational(1, 2))
        def remove(v):
            e = v[4]/eq[4]
            x = v-e*eq
            return Matrix([e, x[2]-x[0], x[3]-x[1]])
        read = [remove(v) for v in rows]
        check("three gauge corrections", remove(eq) == Matrix([1, 0, 0]))
        for v, out in zip(rows, read):
            check("profile versus field", out[2] == v[3]-v[1]-out[0]*(eq[3]-eq[1]))
        total = sum(read, zeros(3, 1))
        check("six linear parts", total == remove(sum(rows, zeros(5, 1))))
        q, u1, u2 = 1+total[0], 1+total[1], total[2]
        r = 1/(u1-u2/2)
        check("six trace weights", sum(z[2]/u2 for z in read) == 1)
        check("sharp coefficient", sum(-r*(z[1]-z[2]/2) for z in read) == r-1)
        check("total deletion", sum(z[0]/q for z in read) == 1-1/q)
        for out in read:
            delta, d2 = Rational(1, 13*n+2), Rational(-1, 17*n+1)
            if u2+d2:
                ell = out[2]/u2
                check("one quotient loss", (out[2]+delta)/(u2+d2)-ell ==
                      (delta-ell*d2)/(u2+d2))


def deletion():
    # Pair-preserving occupied planes. Use unnormalized minors even when
    # the vacuum coefficient vanishes. The reference wedge fills slots 0,1.
    J = Matrix([[0, 1], [-1, 0]])
    planes = [zeros(4, 0), eye(4)]
    for p, q in [(0, 1), (1, 0), (2, 3), (3, -1)]:
        planes.append(Matrix.vstack(p*eye(2), q*eye(2)))
    # A disjoint missing pair plus a genuinely mixed plane. A single
    # chiral pair on each side cannot exercise this singular contraction.
    planes.append(Matrix.vstack(zeros(2), 3*eye(2), 2*eye(2), zeros(2)))
    seen = Counter()
    for A in planes:
        n = A.rows
        half = n//2
        invC = diag(*([J]*(n//4)+[-J]*(n//4)))
        C = -invC
        plus = diag(eye(half), zeros(half))
        minus = eye(n)-plus
        if n == 4:
            words = [w for m in range(5) for w in product(range(n), repeat=m)]
        else:
            words = [w for m in (1, 3, 5, 7) for w in combinations(range(n), m)]
        rank = A.cols
        pi = A*(A.T*A).inv()*A.T
        D = plus*pi+minus*(eye(n)-pi)
        kernel = (eye(n)-D)*invC
        raw = C*D
        check("positive Berezin exponent", raw.T == -raw)
        ket = {sum(1 << i for i in rows): A.extract(rows, range(rank)).det()
               for rows in combinations(range(n), rank)}

        @lru_cache(None)
        def centered(word):
            # Compute the CAR matrix element from the ket towards the bra.
            result = 0
            for mask, value in ket.items():
                for j in reversed(word):
                    creation = j < half
                    bit = 1 << (j ^ 1 if creation else j)
                    if bool(mask & bit) == creation:
                        break
                    if (mask % bit).bit_count() % 2:
                        value = -value
                    if j < half and j % 2:
                        value = -value
                    mask ^= bit
                else:
                    if mask == (1 << half)-1:
                        result += value
            return result

        # Pfaffian expansion of the undivided positive Berezin weight.
        @lru_cache(None)
        def coefficient(idx):
            if not idx:
                return 1
            if len(idx) % 2:
                return 0
            return sum((-1)**(k-1)*raw[idx[0], idx[k]]*
                       coefficient(idx[1:k]+idx[k+1:]) for k in range(1, len(idx)))

        @lru_cache(None)
        def bare(word):
            if len(set(word)) < len(word):
                return 0
            rest = tuple(i for i in range(n) if i not in word)
            whole = word+rest
            parity = sum(i > j for k, i in enumerate(whole) for j in whole[k+1:])
            return (-1)**parity*coefficient(rest)

        for word in words:
            hits = [(k, j, word[:k]+word[k+1:]) for k, j in enumerate(word)]
            for i in range(n):
                op = sum(D[i, j]*centered((j,)+word) for j in range(n))
                un = sum(D[i, j]*bare((j,)+word) for j in range(n))
                entries = [(-1)**k*kernel[i, j]*centered(short) for k, j, short in hits]
                check("centered operator contact", op == sum(entries))
                check("raw minus contact", un == -sum((-1)**k*invC[i, j]*bare(short)
                                                      for k, j, short in hits))
                if word:
                    check("centered field phase", I**(len(word)+1)*op ==
                          -I**(len(word)-1)*sum(entries))
                # T even. Separate its slots from the output before deleting.
                for cut in range(0, len(word)+1, 2):
                    t, y = word[:cut], word[cut:]
                    first = sum((-1)**k*kernel[i, j]*centered(t[:k]+t[k+1:]+y)
                                for k, j in enumerate(t))
                    second = sum((-1)**k*kernel[i, j]*centered(t+y[:k]+y[k+1:])
                                 for k, j in enumerate(y))
                    check("two deletion endpoints", op == first+second)
                    if i < half and first and second:
                        seen["both"] += 1
                    if op and not centered(()) and i < half:
                        seen["zero vacuum"] += 1
                    if un:
                        seen["raw"] += 1
    for name in ("both", "zero vacuum", "raw"):
        check("nontrivial "+name, seen[name] > 0)


def signed():
    e = symbols("e0:6")
    q = 1+sum(e)
    # Keep the raw and incident rows algebraically independent.
    for suffix in ("raw", "incident"):
        sharp, flat, r, gauge, gplus, fplus = symbols(
            " ".join(n+suffix for n in ("sharp", "flat", "r", "gauge", "gplus", "fplus")))
        delta = symbols(suffix+"D0:6")
        positive = list(symbols(suffix+"B0:5"))
        positive.append(fplus-gplus-sum(positive))
        divs = list(symbols(suffix+"v0:5"))
        divs.append((r-1)*sharp-flat-sum(divs))
        R = sharp+flat-sum(delta)-fplus+q*gplus
        gluino = q*(gauge+gplus)-R
        total = 0
        for i in range(6):
            raw = e[i]*gauge+divs[i]+delta[i]+positive[i]
            new = raw-e[i]*gluino/q
            target = divs[i]+delta[i]+positive[i]-e[i]*gplus+e[i]*R/q
            check("individual "+suffix, cancel(new-target) == 0)
            check("gauge cancels "+suffix, cancel(new.diff(gauge)) == 0)
            total += new
        check("total "+suffix, cancel(total-r*sharp+R/q) == 0)
        check("compensated Ward "+suffix, cancel(total+R/q) == r*sharp)
    link, spin = symbols("link spin")
    check("unchanged link", cancel(spin-link-(1-1/q)*spin-(spin-q*link)/q) == 0)
    b, c1, c2, deletion_value, incident, ei = symbols("b c1 c2 deletion_value incident ei")
    conversion = c1-c2-ei/q*(deletion_value+incident)
    check("joint contact change", cancel(b+c2+conversion-
          (b-ei/q*deletion_value+c1-ei/q*incident)) == 0)



def geometry():
    T = [-I*U/2 for U in [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]),
                          diag(1, -1)]]
    for i, j, k in product(range(3), repeat=3):
        A, B, C = T[i], T[j], T[k]
        check("adjoint metric", -2*(A*B).trace() == int(i == j))
        check("commutator transpose", ((A*B-B*A)*C+B*(A*C-C*A)).trace() == 0)
    for v in product(range(-2, 3), repeat=3):
        X = sum((a*U for a, U in zip(v, T)), zeros(2))
        check("unordered Wilson plane", -(X*X).trace().expand() == sum(a*a for a in v)*Rational(1, 2))
    beta, k, z, t = symbols("beta k z t")
    # At a fixed plane 2-Tr U has no linear term in the link tangent.
    defect = t**2/4
    coupling = 4/(beta-2*k)
    weight = -2*defect/coupling-k*defect+z*defect**2
    force = -coupling*weight.diff(t, 2).subs(t, 0)
    check("full Hessian", cancel(force-beta/(beta-2*k)) == 0)
    check("signed collar", cancel(1-force+2*k/(beta-2*k)) == 0)


def loops():
    dims = range(4)
    o = (0,)*4

    def shift(x, i, u):
        return x[:i]+(x[i]+u,)+x[i+1:]

    # One component of the potential at a time, all monomials through
    # degree two. Use six times the exact line integral on each unit edge.
    rows = []
    for nu in dims:
        for p, q in combinations_with_replacement(range(5), 2):
            def scalar(x):
                u = x+(1,)
                return u[p]*u[q]

            def grad(x, i):
                u = x+(1,)
                return int(i == p)*u[q]+int(i == q)*u[p]

            def curl(x, i, j):
                return int(nu == j)*grad(x, i)-int(nu == i)*grad(x, j)

            def slope(i, j, k):
                return curl(shift(o, k, 1), i, j)-curl(o, i, j)

            rows.append([u for i, j in combinations(dims, 2)
                         for u in (curl(o, i, j), *(slope(i, j, k) for k in dims))])
            for i, j, k in combinations(dims, 3):
                check("affine Bianchi", slope(i, j, k)+slope(j, k, i)+slope(k, i, j) == 0)

            @lru_cache(None)
            def edge(x, i):
                if i != nu:
                    return 0
                return scalar(x)+4*scalar(shift(x, i, F(1, 2)))+scalar(shift(x, i, 1))

            def square(x, i, j, side):
                return sum(edge(shift(x, i, u), i)-edge(shift(shift(x, i, u), j, side), i)
                           +edge(shift(shift(x, j, u), i, side), j)-edge(shift(x, j, u), j)
                           for u in range(side))

            def clover(x, i, j, side):
                return F(sum(square(shift(shift(x, i, a), j, b), i, j, side)
                           for a, b in product((-side, 0), repeat=2)), 24*side**2)

            for i, j in permutations(dims, 2):
                for side in (1, 2):
                    check("centered area", clover(o, i, j, side) == curl(o, i, j))
                    check("two curvature stencils", clover(shift(o, i, 1), i, j, side)
                          - clover(shift(o, i, -1), i, j, side) == 2*slope(i, j, i))
                force = sum(square(x, i, j, 1)-square(shift(x, i, -1), i, j, 1)
                            for x in (o, shift(o, j, -1)))
                check("averaged link incidence", force == 12*slope(i, j, i))
    check("all closed affine curls", Matrix(rows).rank() == 6+24-4)


if __name__ == "__main__":
    for test in (inputs, depths, transport, matching, deletion, signed, geometry, loops):
        test()
    for name, count in sorted(COUNT.items()):
        print(f"{name}: {count}")
    print(f"PASS {sum(COUNT.values())} exact finite checks in {len(COUNT)} groups")
    print("The analytic estimates and continuum conclusions require the written proofs.")
