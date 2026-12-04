#!/usr/bin/env python3
"""Exact finite checks for center_block_conditioning.md; Python stdlib only.

The program evaluates finite center orbits of actual SU(2) link fields at
beta=4 log N, never the unrestricted Wilson Haar integral. Full curvature
tensors are checked before selecting six diagnostic tensor components for
the covariance algebra. Those six diagnostics are not called physical
Ward readings. The full Wilson matrix is checked in its independent
I,gamma_0,...,gamma_3 coefficient basis, without matrix inversion.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
from functools import lru_cache
import argparse
import hashlib
import json
from pathlib import Path

COUNTS = defaultdict(int)


def check(group, claim):
    if not claim:
        raise AssertionError(group)
    COUNTS[group] += 1


ONE = (F(1), F(0), F(0), F(0))
ZERO = (F(0),) * 4


def neg(q):
    return tuple(-x for x in q)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


TETRA = []
for axis in range(4):
    for sign in (-1, 1):
        TETRA.append(tuple(F(sign if i == axis else 0) for i in range(4)))
TETRA += [tuple(F(s, 2) for s in signs) for signs in product((-1, 1), repeat=4)]
TETRA = tuple(TETRA)


def shift(x, mu, amount, N):
    y = list(x)
    y[mu] = (y[mu] + amount) % N
    return tuple(y)


@lru_cache(None)
def field(x, mu):
    a, b, c, d = x
    return TETRA[(17*a+11*b+7*c+5*d+3*mu+mu*(a+b+c+d)
                  +2*a*c+3*b*d+a*b*c) % 24]


def path(x, steps, N, signs=None):
    signs = signs or {}
    out = ONE
    edges = []
    for mu, direction in steps:
        if direction < 0:
            x = shift(x, mu, -1, N)
        edge = (x, mu)
        q = field(x, mu)
        if signs.get(edge, 1) < 0:
            q = neg(q)
        if direction < 0:
            q = inv(q)
        out = mul(out, q)
        edges.append(edge)
        if direction > 0:
            x = shift(x, mu, 1, N)
    return out, tuple(edges)


def words(mu, nu):
    return (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
            ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
            ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
            ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))


def curvature(x, N, signs=None, means=None):
    values = []
    for mu, nu in combinations(range(4), 2):
        plane = [F(0), F(0), F(0)]
        for word in words(mu, nu):
            q, edges = path(x, word, N, signs)
            factor = F(1)
            if means is not None:
                hits = [e for e in edges if e in means]
                check("at_most_one_active_edge_per_clover_leaf", len(hits) <= 1)
                if hits:
                    factor = means[hits[0]]
            for a in range(3):
                plane[a] += factor * q[a+1] / 4
        values.extend(plane)
    return tuple(values)


def footprint(x, N):
    return {e for mu, nu in combinations(range(4), 2)
            for word in words(mu, nu) for e in path(x, word, N)[1]}


def color(e):
    x, mu = e
    return sum(x[nu] for nu in range(4) if nu != mu) % 3


def affected_faces(e, N):
    x, mu = e
    return {(base, min(mu, nu), max(mu, nu))
            for nu in range(4) if nu != mu
            for base in (x, shift(x, nu, -1, N))}


def face_data(face, N, signs=None):
    x, mu, nu = face
    return path(x, words(mu, nu)[0], N, signs)


def outer(x, y):
    return [[a*b for b in y] for a in x]


def matrix_sum(matrices, n):
    out = [[F(0) for _ in range(n)] for _ in range(n)]
    for weight, matrix in matrices:
        for i in range(n):
            for j in range(n):
                out[i][j] += weight * matrix[i][j]
    return out


def mm(A, B):
    return [[sum((A[i][k]*B[k][j] for k in range(len(B))), F(0))
             for j in range(len(B[0]))] for i in range(len(A))]


def tr(A):
    return sum((A[i][i] for i in range(len(A))), F(0))


def qform(v, A):
    return sum((v[i]*A[i][j]*v[j] for i in range(len(v))
                for j in range(len(v))), F(0))


def geometry():
    # All residue classes prove the periodic interior pattern; explicit seam
    # representatives cover every seam type at each listed physical period.
    for N in (36, 39, 42, 45, 48, 51, 54, 57, 60):
        sites = product((0, 1, 2, N-1), repeat=4)
        for x in sites:
            for mu, nu in combinations(range(4), 2):
                _, edges = face_data((x, mu, nu), N)
                for direction in range(4):
                    for c in range(3):
                        check("periodic_color_and_seam_geometry",
                              sum(e[1] == direction and color(e) == c
                                  for e in edges) <= 1)
        for direction in range(4):
            for c in range(3):
                residue_count = sum(color((x, direction)) == c
                                    for x in product(range(3), repeat=4))
                check("exact_block_cardinality",
                      residue_count * (N//3)**4 == N**4//3)


def adjoint(q):
    columns = []
    for a in range(3):
        e = tuple(F(int(i == a+1)) for i in range(4))
        columns.append(mul(mul(q, e), inv(q))[1:])
    return tuple(tuple(columns[j][i] for j in range(3)) for i in range(3))


def wilson_coefficients(N, mass, flips):
    # Exact coefficients in the linearly independent spin basis
    # I,gamma_0,gamma_1,gamma_2,gamma_3. This is the full site/color matrix.
    A = defaultdict(F)
    for x in product(range(N), repeat=4):
        for a in range(3):
            A[(x, x, a, a, -1)] += mass + 4
        for mu in range(4):
            y = shift(x, mu, 1, N)
            q = field(x, mu)
            if (x, mu) in flips:
                q = neg(q)
            R = adjoint(q)
            seam = -1 if mu == 0 and x[0] == N-1 else 1
            for a in range(3):
                for b in range(3):
                    z = F(seam, 2) * R[a][b]
                    A[(x, y, a, b, -1)] -= z
                    A[(x, y, a, b, mu)] += z
                    A[(y, x, b, a, -1)] -= z
                    A[(y, x, b, a, mu)] -= z
    return dict(A)


def full_wilson_check():
    N = 3
    flips = {(x, mu) for x in product(range(N), repeat=4) for mu in range(4)
             if (sum(x) + mu) % 3 == 0}
    for q in TETRA:
        check("binary_tetrahedral_unit_norm", sum(a*a for a in q) == 1)
        check("adjoint_center_invariance", adjoint(q) == adjoint(neg(q)))
    for mass in (F(-1, 2592), F(-1, 2)):
        A = wilson_coefficients(N, mass, set())
        B = wilson_coefficients(N, mass, flips)
        check("full_wilson_entry_support", set(A) == set(B))
        for key in A:
            check("full_wilson_spin_basis_coefficients", A[key] == B[key])
    return {"period": N, "full_matrix_dimension": 12*N**4,
            "flipped_links": len(flips), "masses": ["-1/2592", "-1/2"],
            "scope": "Exact full I/gamma coefficient equality; no cofactor inversion."}


def conditional_case(N):
    origin = (0, 0, 0, 0)
    t = N//3
    sinks = [(t+d, 0, 0, 0) for d in (-1, 0, 1)]
    source_edges = footprint(origin, N)
    sink_edges = set().union(*(footprint(x, N) for x in sinks))
    check("actual_separated_source_supports", not source_edges & sink_edges)
    source_active = sorted(e for e in source_edges if e[1] == 1 and color(e) == 1)[:2]
    sink_active = sorted(e for e in sink_edges if e[1] == 1 and color(e) == 1)[:2]
    active = tuple(source_active + sink_active)
    check("nonempty_independent_test_block", len(active) == 4 and len(set(active)) == 4)
    faces = set().union(*(affected_faces(e, N) for e in active))
    B = []
    for e in active:
        incident = affected_faces(e, N)
        B.append(sum((face_data(p, N)[0][0] for p in incident), F(0)))
    for p in faces:
        q, edges = face_data(p, N)
        check("actual_affected_face_partition", len(set(edges) & set(active)) == 1)
        check("actual_half_integral_trace", (2*q[0]).denominator == 1)
    for b in B:
        check("full_six_staple_range", abs(b) <= 6 and (4*b).denominator == 1)
    ratios = [F(N) ** int(8*b) for b in B]
    means = {e: (r-1)/(r+1) for e, r in zip(active, ratios)}
    configs = list(product((-1, 1), repeat=len(active)))
    raw_weights = [F(N)**int(4*sum((b*s for b, s in zip(B, signs)), F(0)))
                   for signs in configs]
    total_weight = sum(raw_weights)
    weights = [w/total_weight for w in raw_weights]
    rows = []
    for signs, w in zip(configs, weights):
        sign_dict = dict(zip(active, signs))
        tilted = F(1)
        for e, s in zip(active, signs):
            tilted *= (1+s*means[e])/2
        check("actual_logarithmic_coupling_weights", w == tilted)
        changed_action = sum((face_data(p, N, sign_dict)[0][0] for p in faces), F(0))
        check("actual_wilson_action_factorization",
              changed_action == sum((b*s for b, s in zip(B, signs)), F(0)))
        source = curvature(origin, N, sign_dict)
        row = []
        for x in sinks:
            sink = curvature(x, N, sign_dict)
            row.extend(a*b for a in source for b in sink)
        rows.append(tuple(row))
    source_bar = curvature(origin, N, means=means)
    predicted = []
    for x in sinks:
        sink_bar = curvature(x, N, means=means)
        predicted.extend(a*b for a in source_bar for b in sink_bar)
    empirical = [sum((w*row[i] for w, row in zip(weights, rows)), F(0))
                 for i in range(len(predicted))]
    for actual, expect in zip(empirical, predicted):
        check("complete_four_leaf_curvature_tensor", actual == expect)
    # Six nonconstant scalar components of the complete tensor are diagnostics
    # for the universal vector covariance identity, not six measured Ward rows.
    varying = [i for i in range(len(predicted)) if len({row[i] for row in rows}) > 1]
    check("six_nonconstant_tensor_diagnostics", len(varying) >= 6)
    selected = varying[:6]
    f = [[row[i] for i in selected] for row in rows]
    subsets = [()] + [(i,) for i in range(4)] + list(combinations(range(4), 2))
    coefficients = {}
    for subset in subsets:
        coefficients[subset] = [sum((row[a]*product_sign(signs, subset)
                                     for signs, row in zip(configs, f)), F(0))/16
                                for a in range(6)]
    for signs, row in zip(configs, f):
        for a in range(6):
            check("exact_degree_two_center_polynomial",
                  row[a] == sum((v[a]*product_sign(signs, s)
                                  for s, v in coefficients.items()), F(0)))
    mean = [empirical[i] for i in selected]
    centered = [[row[i]-mean[i] for i in range(6)] for row in f]
    cov = matrix_sum(((w, outer(v, v)) for w, v in zip(weights, centered)), 6)
    tilde = []
    for e in range(4):
        tilde.append([coefficients[(e,)][a] + sum(
            (means[active[j]]*coefficients[tuple(sorted((e, j)))][a]
             for j in range(4) if j != e), F(0)) for a in range(6)])
    decomposition = [(1-means[active[e]]**2, outer(tilde[e], tilde[e]))
                     for e in range(4)]
    decomposition += [((1-means[active[e]]**2)*(1-means[active[j]]**2),
                       outer(coefficients[(e,j)], coefficients[(e,j)]))
                      for e, j in combinations(range(4), 2)]
    cov_formula = matrix_sum(decomposition, 6)
    for i in range(6):
        for j in range(6):
            check("complete_conditional_covariance_entries", cov[i][j] == cov_formula[i][j])
    for e in active:
        check("running_stiffness_conditional_variance_floor",
              1-means[e]**2 >= F(N)**-48)
    haar_cov = matrix_sum(((F(1), outer(v, v)) for s, v in coefficients.items() if s), 6)
    limit = F(N)**-96 / (F(4*N**4, 3)+1)
    directions = [[F(int(i == j)) for i in range(6)] for j in range(6)]
    directions += [[F(((i+1)*(j+2)) % 7-3) for i in range(6)] for j in range(12)]
    for v in directions:
        check("polynomial_local_gain_quadratic_checks", qform(v,cov) >= limit*qform(v,haar_cov))
    Q = matrix_sum(((w, outer(row,row)) for w,row in zip(weights,f)),6)
    Qbar = outer(mean,mean)
    contrasts = []
    for u,v in ((1,0),(0,1),(1,-2),(2,3)):
        J = [[F(0) for _ in range(6)] for _ in range(6)]
        for i,j,w in ((2,5,F(u,2)),(3,4,F(-u,2)),(0,3,F(v,2)),(1,2,F(-v,2))):
            J[i][j] += w
            J[j][i] += w
        second = tr(mm(mm(mm(J,Q),J),Q))
        conditioned_second = tr(mm(mm(mm(J,Qbar),J),Qbar))
        exact_loss = 2*tr(mm(mm(mm(J,cov),J),Qbar)) + tr(mm(mm(mm(J,cov),J),cov))
        check("independent_two_history_contrast_variance",
              second-conditioned_second == exact_loss and exact_loss >= 0)
        contrasts.append({"u":u,"v":v,"strict_loss":exact_loss>0})
    # Check the generated-group formula, including its exp(-beta sum B)
    # normalization, on an additional actual center generator. The theorem
    # applies unchanged to the archived four/sixteen-mask groups; their
    # all-origin tag cancellation is credited to that separate source proof.
    extra = next(e for e in sorted(source_edges) if e[1] == 2 and e not in active)
    combined_faces = faces | affected_faces(extra, N)
    combined_den = F(0)
    combined_num = [F(0) for _ in predicted]
    direct_den = F(0)
    direct_num = [F(0) for _ in predicted]
    for h in (-1,1):
        hsign = {extra:h}
        Bh = [sum((face_data(p,N,hsign)[0][0] for p in affected_faces(e,N)), F(0))
              for e in active]
        Eh = sum((1-face_data(p,N,hsign)[0][0] for p in combined_faces), F(0))
        exp0 = -4*(Eh+sum(Bh))
        check("generated_group_integral_action_exponent", exp0.denominator == 1)
        Wh = F(N)**int(exp0)
        mh = {}
        for e,b in zip(active,Bh):
            Wh *= F(N)**int(4*b)+F(N)**int(-4*b)
            r=F(N)**int(8*b)
            mh[e]=(r-1)/(r+1)
        combined_den += Wh
        sh=curvature(origin,N,hsign,means=mh)
        rb=[]
        for x in sinks:
            kh=curvature(x,N,hsign,means=mh)
            rb.extend(a*b for a in sh for b in kh)
        for a in range(len(rb)):
            combined_num[a] += Wh*rb[a]
        h_direct_den=F(0)
        for signs in configs:
            sd=dict(zip(active,signs))
            sd[extra]=h
            energy=sum((1-face_data(p,N,sd)[0][0] for p in combined_faces),F(0))
            exponent=-4*energy
            check("generated_group_exact_running_weight",exponent.denominator==1)
            weight=F(N)**int(exponent)
            direct_den+=weight
            h_direct_den+=weight
            sh=curvature(origin,N,sd)
            rd=[]
            for x in sinks:
                kh=curvature(x,N,sd)
                rd.extend(a*b for a in sh for b in kh)
            for a in range(len(rd)):
                direct_num[a]+=weight*rd[a]
        check("generated_group_cosh_normalization",h_direct_den==Wh)
    check("generated_group_partition_identity",direct_den==combined_den)
    for a in range(len(predicted)):
        check("generated_group_complete_curvature_tensor",
              direct_num[a]/direct_den==combined_num[a]/combined_den)
    return {"N":N,"source_time":0,"sink_times":[x[0] for x in sinks],
            "active_links":[[list(x),mu] for x,mu in active],
            "six_staple_sums":[str(b) for b in B],
            "enumerated_center_lifts":len(configs),
            "full_curvature_tensor_components":len(predicted),
            "diagnostic_tensor_indices":selected,"contrast_checks":contrasts,
            "generated_group_lifts":32,
            "generated_group_extra_link":[list(extra[0]),extra[1]],
            "beta":"4 log N (weights evaluated as exact rational powers of N)"}


def product_sign(signs, subset):
    out = 1
    for i in subset:
        out *= signs[i]
    return out


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    geometry()
    wilson=full_wilson_check()
    cases=[conditional_case(N) for N in (36,39,42)]
    result={"status":"passed","author":"OpenAI ChatGPT GPT-6 Astra Pro /root/ward_research",
            "operator":"Li Botao","scientific_input":"700f96551bdab198120074e2c5b9bb5bc847adf2",
            "assertions":dict(sorted(COUNTS.items())),"total_assertions":sum(COUNTS.values()),
            "full_Wilson_check":wilson,"actual_conditional_cases":cases,
            "scope":"Exact finite original-link and conditional-center identities; no unrestricted Haar integral or negative Ward sign.",
            "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    data=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(data)
    print(data,end="")


if __name__=="__main__":
    main()
