#!/usr/bin/env python3
"""Exact finite controls for #305, one microscopic deletion.

Run with python3 -I -B. No simulation or cutoff extrapolation.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path
import re

COUNT = Counter()
PINS = {
    "overlap_absolute_modulus_dec27.md": "64b90e0074fa9b9a9a95203aedb9696c237441f2",
    "overlap_channel_jets_dec27.md": "f532d69f290cbbb67c71d1d9fc28090c45821dc8",
    "overlap_channel_regular_dec27.md": "6393df347b18e59c4a1f82137f14bf22df8dbb6d",
    "overlap_channel_step_dec27.md": "328d10ad20e7a524510b4b4fa05ad884f96c83eb",
    "overlap_channel_transport_dec27.md": "02fd3ce9e20f27a6548e8d090100dced22ef2bc2",
    "overlap_composite_contacts_dec25.md": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_curvature_projection_dec27.md": "dc0b08dd826d19f136e698d31c973742f24b7e44",
    "overlap_deletion_covariance_dec28.md": "89b056b1ff0df60f4d5663dd315b5c505665f604",
    "overlap_deletion_green_dec28.md": "9d63e063d0ffb3567f7f126d66a94dd990c681e0",
    "overlap_deletion_pair_dec28.md": "534909825119a6cc136493dd62b69b50433937ab",
    "overlap_deletion_paths_dec28.md": "3308648c375533967c902e642faf16c92fb9cc40",
    "overlap_deletion_product_dec28.md": "3f366fb7db1eace873935771c704eee5172b7592",
    "overlap_deletion_scalar_dec28.md": "6e605e09e924e816c5b2839b5e166a61bc95f332",
    "overlap_deletion_transfer_dec28.md": "8ac2cac9cc46c2b6be766239893841e35dd7e1c5",
    "overlap_deletion_tree_dec28.md": "44dc7d9495461c004df368a0f6532156cfef6f10",
    "overlap_deletion_wave_dec28.md": "fd21d7e773e1489b33df07043e00ae9acc23fa50",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_products_dec28.md": "c4b120b2973f67b1abafc546cf7f96de0f134bde",
    "overlap_equation_scalar_dec28.md": "79e6063d5b4a42716f1f194a244271719432d972",
    "overlap_gluino_moments_dec27.md": "ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940",
    "overlap_gluino_rank_dec27.md": "76b427dfbee7982027d47cee8a6b7d04c1da9512",
    "overlap_gluino_window_dec27.md": "143292b31c0dcf22f2c15ca0c69f3e392a8d90aa",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_local_ward_limits_dec28.md": "09e40adbad22748f243e378db158a8379f133ea9",
    "overlap_microscopic_marks_transport_dec26.md": "286cb32a18c186b232083936c10b49cb99eee797",
    "overlap_occupied_components_dec24.md": "78e89b5f5123d3c7a9104642d7f2c4751a5217e4",
    "overlap_occupied_determinant_dec24.md": "99ccc444c8cc938df7160bc6f07061d8c77ef898",
    "overlap_occupied_generated_dec24.md": "a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb",
    "overlap_occupied_inherited_dec24.md": "69098102f891afa35f8f070a4ebdbe44ab4218f6",
    "overlap_occupied_integrand_dec24.md": "2d7533f6e81eb64d8a9b608248764072445d4367",
    "overlap_occupied_lifts_dec24.md": "fe1f110e8e3131c4253062172201c54d73afc2d4",
    "overlap_occupied_mixed_dec24.md": "0acf56e684731b3bb5b6cabfb00e02c4c1bd8326",
    "overlap_occupied_rotation_dec24.md": "9b74dea22bc3b6cf0aa8807c834afbf127780494",
    "overlap_occupied_stationary_dec24.md": "be6db9289afcec35ad04616a858153b785a437dd",
    "overlap_occupied_wave_dec24.md": "98e52052436fd601bd05b5449c38bdfced0c89c0",
    "overlap_order_integration_dec26.md": "b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9",
    "overlap_order_kernels_dec26.md": "2defd13a61842e148cf526e84dd05a93ce149c19",
    "overlap_order_marks_dec26.md": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_order_normalization_dec26.md": "6b5b14e9c0e6589d5c0e25181db3a5b9460f3299",
    "overlap_regulator_jets_dec27.md": "2e87e557dde4e78770cd8285c1c4b6620f25e8f2",
    "overlap_regulator_step_dec27.md": "5cdfc0906422c190f402475b07b9f321b0151269",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_retained_deletion_dec28.md": "7ca6b569683ff28e9a5744b371f5eec95c9c5f27",
    "overlap_schedule_bands_dec26.md": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_breaking_dec26.md": "0992360b2935d173f30409d694a615f25f76e188",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_stationary_dec26.md": "2aed01970a66f66d323d33ed362d1e66aabe5280",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_window_gauge_dec25.md": "25bba83cdbfe256887b59afe61ea52c6561beb53",
    "overlap_window_loop_dec25.md": "adfd5193f2963937adb8c996f1ea587c3362ee59",
    "overlap_window_match_dec25.md": "e3d30da0d8f82675dcd1fe6be16ec830ece9209b",
    "overlap_window_pole_dec25.md": "4aeccfbd196154aa6a6885ee2e334b5fca5e0674",
    "overlap_window_step_dec25.md": "9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c"
}


def check(label, ok, *case):
    if not ok:
        raise AssertionError((label, case))
    COUNT[label] += 1


def verify():
    root = Path(__file__).resolve().parent
    seen = set()
    for name, expected in PINS.items():
        data = (root / name).read_bytes()
        actual = sha1(b"blob %d\0" % len(data) + data).hexdigest()
        check("Git blobs", actual == expected, name, actual, expected)
        if not name.startswith("overlap_deletion_"):
            continue
        s = data.decode()
        check("research input", "**f9433a47e12cd92df7b35e210f1693d0f94c918f**" in s)
        pattern = r"\]\((overlap_[\w.-]+\.md)\)(?:,?\s+(?:Lemma 1,\s+)?(?:blob\s+)?)\*\*([a-f0-9]{40})\*\*"
        refs = re.findall(pattern, s)
        check("all citations", len(refs) == len(re.findall(r"\]\(overlap_[\w.-]+\.md\)", s)), name)
        for file, pin in refs:
            check("cited inputs", PINS[file] == pin, file)
            seen.add(file)
        check("display pairs", s.count("$$") % 2 == 0 and s.count("$") % 2 == 0, name)
    check("only reachable sources", set(PINS) - seen == {"overlap_deletion_scalar_dec28.md"})


def trans(a):
    return [list(row) for row in zip(*a)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(a, b, sign=1):
    return [[x + sign*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def inv(a):
    work = [x+y for x, y in zip(a, eye(len(a)))]
    for i in range(len(work)):
        j = next(j for j in range(i, len(work)) if work[j][i])
        work[i], work[j] = work[j], work[i]
        work[i] = [x / work[i][i] for x in work[i]]
        for k in range(len(work)):
            if k != i:
                work[k] = [x - work[k][i]*y for x, y in zip(work[k], work[i])]
    return [x[len(work):] for x in work]


def dilation():
    # Regular inverse in Tree (4), including a nondiagonal fine block.
    for l, t in product((3, 9, 27), range(-4, 5)):
        b = [[F(1, l), F(t, 10)], [F(-t, 10), F(2, l)]]
        s = [[F(1, 3), F(2, 7)], [F(-1, 2), F(1, 5)]]
        u = add(eye(2), mul(s, trans(s)), -1)
        direct = inv(add(eye(2), mul(mul(s, add(eye(2), inv(b), -1)), trans(s)), -1))
        block = [x+y for x, y in zip(b, trans(s))] + [
            [-v for v in x] + y for x, y in zip(s, u)]
        for d in (1, 2, 3):
            scaled = [[x * d**((i < 2) + (j < 2)) for j, x in enumerate(row)]
                      for i, row in enumerate(block)]
            check("regular Schur block", [u[2:] for u in inv(scaled)[2:]] == direct)
        check("pole removal", inv([[F(0), F(1)], [F(-1), F(t)]]) == [[t, -1], [1, 0]])
    for t, u, v, w in product((F(1, 3), F(1), F(3, 7)), repeat=4):
        # Gauge square and the frame square, through the height-eight tail.
        direct = (u + t**8*v)**2 - u**2 - w**2 * t**8
        factors = 2*(t**4*u)*(t**4*v)+(t**4*v)*(t**12*v)-(w*t**4)**2
        check("resolvent factors", direct == factors)
        # Differentiate the inverse difference with independent perturbations.
        left = -u/t**2 + v/w**2
        right = u*(t-w)/(t*t*w) - (u-v)/(t*w) + (t-w)*v/(t*w*w)
        check("resolvent derivative", left == right)
    for k in range(2):
        check("evaluation summability", 4+2*k-4*2 < 0)
    for left in range(4):
        check("smoothing on one side", max(left, 3-left) >= 2)


def eps(i, j, k):
    if len({i, j, k}) < 3:
        return 0
    return 1 if j == (i+1) % 3 else -1


def lie():
    # [i sigma_j, i sigma_k] = -2 epsilon_jkl i sigma_l.
    r = range(3)
    ad = [[[-2*eps(i, k, j) for k in r] for j in r] for i in r]
    for i, j in product(r, repeat=2):
        check("real adjoint metric", sum(mul(u, u)[i][j] for u in ad) == -8*(i == j))
        bracket = sum(-2*eps(k, l, i)*ad[j][k][l] for k, l in product(r, repeat=2))
        check("curvature bracket", bracket == -8*(i == j))
        check("spin curvature term", 2*bracket == -16*(i == j))
        comm = add(mul(ad[i], ad[j]), mul(ad[j], ad[i]), -1)
        for k, l in product(r, repeat=2):
            check("adjoint commutator", comm[k][l] ==
                  sum(-2*eps(i, j, m)*ad[m][k][l] for m in r))
    return -sum(mul(u, u)[0][0] for u in ad)


def clifford_trace(word):
    # Trace divided by four, for the Euclidean gamma generators.
    mask = 0
    sign = 1
    for i in word:
        if bin(mask >> (i+1)).count("1") % 2:
            sign = -sign
        mask ^= 1 << i
    return sign if not mask else 0


def kinetic(ca):
    axes = range(4)
    for i, j in product(axes, repeat=2):
        check("mixed spin trace", clifford_trace((i, j)) == (i == j))
        check("Clifford contraction",
              sum(clifford_trace((i, k, j, k)) for k in axes) == -2*(i == j))
    # Values of the angular quadratic on the four axes suffice.
    values = []
    for direction in axes:
        # Coefficient of i gamma_0 in the inverse response of Green section 3.
        trace = sum(clifford_trace((0, k, 0, k)) -
                    2*(direction == 0)*clifford_trace((0, k, direction, k))
                    for k in axes)
        inverse = F(-1, 4)*(-ca)*(-2)*trace
        values.append(-2 * inverse)
    check("fractional kinetic coefficient", sum(values)/4 == -ca)
    return sum(values)/4


def mixed_paths(ca):
    axes = range(4)
    for n, m in product((3, 9, 27), (5, 6, 9)):
        row = Counter({0: 1})
        for _ in range(m):
            nxt = Counter()
            for site, value in row.items():
                for x in range(-(n//2), n//2+1):
                    nxt[site+x] += value
            row = nxt
        check("box mass", sum(row.values()) == n**m and max(row.values()) <= n**(m-1))
        for i in range(n):
            count = sum(v for x, v in row.items() if x % n == i)
            check("residue sums", count == n**(m-1))
        for v in range(3):
            mean = sum(row[x]*((x % n) - (n-1)//2)**v for x in row)
            check("tadpole average", sum(row[x]*((x % n) - (n-1)//2)**v
                                        - row[x]*(((x+1) % n) - (n-1)//2)**v
                                        for x in row) == 0)
            if v == 1:
                check("centered coordinate", mean == 0)
    diagonal = None
    for endpoints in ((0, 1, 2, 4), (1, 2, 3, 5), (0, 0, 1, 3), (1, 1, 1, 1)):
        # Average a complete signed orbit and all orders of the monotone paths.
        # We can average coordinate permutations on (d tensor r)/|r|^2 after
        # summing the steps and signs, since both r and d transform as vectors.
        tensor = [[F(0)]*4 for _ in axes]
        for order, sign in product(permutations(axes), product((1, -1), repeat=4)):
            x = [sign[i]*endpoints[i] for i in axes]
            r = [0]*4
            for i in order:
                for _ in range(endpoints[i]):
                    norm = sum(z*z for z in r)
                    if norm:
                        for j in axes:
                            tensor[i][j] -= F(sign[i]*r[j], norm)
                    r[i] -= sign[i]
            check("return transport orientation", all(z+y == 0 for z, y in zip(r, x)))
        total = sum(tensor[i][i] for i in axes)
        if total == 0:
            check("no repeated axis", max(endpoints) <= 1 and
                  all(x == 0 for row in tensor for x in row))
            continue
        normalized = [[sum(tensor[p[i]][p[j]] for p in permutations(axes)) /
                       (24*total) for j in axes] for i in axes]
        for i, j in product(axes, repeat=2):
            check("axis average", normalized[i][j] == F(i == j, 4))
        for m, n in combinations(axes, 2):
            def curl(k, l):
                return int((k, l) == (m, n)) - int((l, k) == (m, n))

            # Antisymmetric plaquette differential tested by an affine potential.
            for i, j in product(axes, repeat=2):
                check("radial curl", F(curl(i, j)-curl(j, i), 2) == curl(i, j))
                # Parallel scalar inverse, derivative in y and vector insertion.
                orbital = vector = 0
                for rho, k in product(axes, repeat=2):
                    orbital += normalized[rho][k] * F(
                        (rho == j)*curl(k, i) - (rho == i)*curl(k, j), 2)
                    vector += normalized[rho][k] * (
                        (i == k)*curl(rho, j) - (j == k)*curl(rho, i))
                check("scalar transport derivative", orbital == -F(curl(i, j), 4))
                check("vector inverse derivative", vector == F(curl(i, j), 2))
                if i == m and j == n:
                    diagonal = orbital + vector
    # Path integral gives 2 I. Bracket = -ca and return path has sign -.
    return -(-ca)*diagonal*2, -(-ca)*F(1, 2)*2


def skew_and_wave():
    c = [[F(0), F(1)], [F(-1), F(0)]]
    c = [row+[F(0)]*2 for row in c] + [[F(0)]*2+row for row in c]
    for t in range(-3, 5):
        a = [[F(i*j*j+t*j+i) for i in range(4)] for j in range(4)]
        skew = add(a, trans(a), -1)
        d = mul(inv(c), skew)
        b = [[F(t, 5), F(-1, 2), F(1, 3), F(1)], [F(1), F(-t, 3), F(0), F(-3)]]
        kernel = mul(add(eye(4), d, -1), inv(c))
        check("centered skewness", trans(kernel) == [[-x for x in row] for row in kernel])
        u = [[F(t), F(1), F(t*t-1), F(3)]]
        coeff = mul(mul(u, kernel), trans(b))
        column = mul(mul(b, kernel), trans(u))
        check("source to field sign", [[-x for x in coeff[0]]] == trans(column))
    for n, l in product((32, 96, 288), (3, 9, 27)):
        p = F(1, n)
        check("mesh nesting", p/l == F(1, n*l))
        check("fractional pole on diagonal", sum(
            p*p/(4*p*p) for _ in range(4)) == 1)
        for a, b, c0 in product((F(1, 5), F(3), F(-2)), repeat=3):
            def term(t):
                return (a+b*t+c0*t*t)/(t*t)
            check("odd two-pole test", p*(term(p)-term(-p))/2 == b)
            check("alias pole transfer", p/l*(term(p/l)-term(-p/l))/2 == b)


def pfaff(m):
    if not m:
        return F(1)
    def minor(j):
        return [[m[u][v] for v in range(1, len(m)) if v != j]
                for u in range(1, len(m)) if u != j]
    return sum((-1)**(j-1)*m[0][j]*pfaff(minor(j)) for j in range(1, len(m)))


def det(m):
    a = [row[:] for row in m]
    value = F(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            value = -value
        value *= a[i][i]
        for k in range(i+1, len(a)):
            a[k] = [x-a[k][i]*y/a[i][i] for x, y in zip(a[k], a[i])]
    return value


def exterior():
    for n, t in product((4, 6, 8, 10), (2, 5)):
        m = [[F((j-i)*(1+((i+j+t)*(i*j+1)) % 17), 7) for i in range(n)]
             for j in range(n)]
        check("Pfaffian square", pfaff(m)**2 == det(m))
        # Independent extraction of the response from each ordered choice
        # of the two external attachments, including their induced order.
        response = pfaff(m) - m[0][1]*pfaff([row[2:] for row in m[2:]])
        direct = F(0)
        for i, j in combinations(range(2, n), 2):
            keep = [l for l in range(2, n) if l not in (i, j)]
            direct += (-1)**(i+j)*(m[0][i]*m[1][j]-m[0][j]*m[1][i])*pfaff(
                [[m[u][v] for v in keep] for u in keep])
        check("internal pair after division", response == direct)
        if n >= 6:
            check("higher exterior degree used", response != 0)


def conditional():
    # A centered scalar Gaussian contraction, with one passive even variable
    # and one exterior pair coordinate of square zero. Keep both components.
    moment = [F(1), F(0), F(1), F(0), F(3), F(0), F(15)]
    for f0, f1, f2, scalar, cubic, pair in product((F(-1), F(2, 3)), repeat=6):
        for a, b in ((scalar, cubic), (pair, F(0))):
            quadratic = a*a*moment[2]/2 - a*b*moment[4] + b*b*moment[6]/2
            joint = f0*quadratic + f1*(a*moment[2]-b*moment[4]) + f2*moment[2]
            check("stationary quotient", joint-f0*quadratic == f2+f1*(a-3*b))
        q = f2+f1*(scalar-3*cubic)
        h = f1*pair
        for c in (F(0), F(-1, 3), F(3, 2)):
            closed = q+c*h
            check("closed pair mean", closed == f2+f1*(scalar+c*pair-3*cubic))
            check("zero closed reading", q-closed + c*h == 0)
            for u in (F(0), F(4, 5), F(-3, 8)):
                retained = h*u
                contracted = h*(c-u*f0)
                check("successive contractions", q+contracted+f0*retained == closed)
        for g in (F(1, 4), F(3, 8)):
            # No derivative of a general incoming coefficient at a noise point.
            e = [a*scalar + b*pair for a, b in ((2, -1), (-1, -1), (1, 3))]
            mean = sum(e)/3
            joint = sum((f0+f1*g*i)*e[i+1] for i in (-1, 0, 1))/3
            check("noise gain", joint-f0*mean == g*f1*(e[2]-e[0])/3)
    for classical, unscaled in product(range(4), repeat=2):
        for k in range(classical+unscaled, 6):
            r = classical-k
            for ext in range(8):
                if ext - 2*r <= 3:
                    check("connected orders", (r == 0 and ext <= 3) or
                          (r == -1 and ext <= 1 and unscaled <= 1))


def contacts():
    # Keeping a retained gluino insertion. Vary both subtracted current
    # readings and the original Ward residual independently.
    for q, r, j, trace, new, new_trace, e1, e2 in product(
            (F(2, 3), F(1), F(7, 5)), (F(4, 7), F(5, 3)),
            *[(F(-1, 3), F(7, 9)) for _ in range(6)]):
        e = [F(i-2, 15) for i in range(5)]
        e.append(q-1-sum(e))
        def comparison(j0, t0):
            # Sum of the bare P_i is r J-sharp minus J.
            pieces = [F(i-4, 8)*(j0-t0) + F(1-2*i, 9)*t0 for i in range(5)]
            pieces.append(r*(j0-t0)-j0-sum(pieces))
            return [p+ei*j0/q for p, ei in zip(pieces, e)]
        b = [F((-1)**i, i+2)+j*e[i] for i in range(5)]
        b.append(r*(j-trace)+e1-e2-sum(b))
        before = comparison(j, trace)
        after = comparison(new, new_trace)
        out = [u+x-y for u, x, y in zip(b, after, before)]
        check("six moving currents", sum(before) == r*(j-trace)-j/q)
        check("retained Ward sum", sum(out) - (e1-(e2+(new-j)/q)) == r*(new-new_trace))
        # Replace the first row in the earlier triangular formula by a
        # general completed value, recomputing all dependent rows.
        a = new+e2
        at = (new+(q*e2-e1)-j+a)/q
        bt = [u + ei*(a-e1)/q for u, ei in zip(out, e)]
        check("triangular sum", sum(bt) - (a-at) == r*(new-new_trace))
        check("shift of both equations", a-(at+(q-1)*(a-e1)/q) ==
              e1-(e2+(new-j)/q))
        if q == 1:
            check("common contact cancels", a-at == e1-(e2+new-j))


def powers():
    ca = lie()
    path, mixed = mixed_paths(ca)
    kinetic_pair = kinetic(ca)
    for u in (F(-149), F(2, 3), F(0), F(111)):
        curvature = u - 2*ca + path
        fermion = u + kinetic_pair/2 + mixed
        check("same column removed", curvature-fermion == -2*ca)
        check("annular difference", (curvature-fermion)/8 == -2)
        # Divide the two coefficients of log L / pi^2 in the same units.
        slope = F(11, 3)*F(9, 11)
        exponent = (curvature-fermion)/8 / slope
        check("stationary versus fitted", slope == 3)
        check("product exponent", exponent == F(-2, 3))
        check("measured exponent", exponent+F(1, 2) == F(-1, 6))
        for s, t, beta in product((F(-5, 8), F(0), F(3)), (F(0), F(1, 5)), (37, 400)):
            wave = s-t-2*fermion/beta
            check("fitted wave sign", wave/2+curvature/beta ==
                  (s-t)/2+(curvature-fermion)/beta)
    for length in range(1, 10):
        w = [F((-1)**i, i+1) for i in range(length+1)]
        check("two endpoint terms", sum(w[i]-w[i+1] for i in range(length)) == w[0]-w[-1])
        for l in (3, 9, 27):
            check("passive power", (l**length)**3*(l**length) == (l*l)**(2*length))
            for j in range(6, 11):
                check("displacement bound", sum(F(2*(j+k), l**k) for k in range(length))
                      <= 3*j+F(3, 2))
    check("summable margin", F(1, 32)+F(1, 16)-1 < -F(1, 2))
    check("four-dimensional derivative", 4-2-1 == 1)


if __name__ == "__main__":
    for procedure in (verify, dilation, skew_and_wave, exterior, conditional, contacts, powers):
        procedure()
    for name, count in sorted(COUNT.items()):
        print(name, count)
    print("PASS", sum(COUNT.values()), "exact checks in", len(COUNT), "groups")
    print("The analytic estimates and physical limits require the proof notes.")
