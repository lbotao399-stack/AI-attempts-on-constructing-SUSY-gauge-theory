#!/usr/bin/env python3
"""Exact examples for Application and Edge. Requires SymPy 1.14.

The finite spectra below do not model a continuous boost orbit.
They test the gradings, signs and reflected quotients only. No
analytic continuation, spectral limit or uniform gap is certified.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, symbols, zeros


PINS = {
    "../mass_gap_20261227/README.md": "d5f99f046b3622f79c12102d7f449cb5e06f4d78",
    "../mass_gap_20261227/gap_nonvanishing_dec27.md": "db9b5c803b8e8a260c570a14ef044d43b34a7564",
    "../mass_gap_20261227/gap_periodic_functional_dec27.md": "5b97cfa598c48f5c59d61b9f3732494cbe89a2e7",
    "../mass_gap_20261227/gap_periodic_functional_review_dec27.md": "873610dbd652923a66e40e70a57d60415c1f453d",
    "../mass_gap_20261227/gap_sector_dec27.md": "83446d92ef8b538238f644477c7d1870041ae275",
    "../mass_gap_20261227/gap_separated_descent_dec27.md": "a046b43518cbd0b8e5e67475ab84aad0e2a076db",
    "../mass_gap_20261227/gap_twisted_band_dec27.md": "e176c6c964288af87196c09aca8254ffd5346b38",
    "../mass_gap_20261227/gap_twisted_pair_dec27.md": "0f4334c04f2629329b591f6da73ff810f4751549",
    "../mass_gap_20261227/gap_twisted_pair_review_dec27.md": "ea2f9a612ef50cbdb41cbeea8b166a2631961a87",
    "overlap_antiperiodic_common_dec25.md": "7b906167516995dad0b39bbe0d74309ae5ea4eb4",
    "overlap_division_small_dec24.md": "f96d956f87a57a263ab083e8f49b8460e0f8896c",
    "overlap_forward_cone_dec26.md": "d62c681a43badce702f3eccd0bf1cf00f0b3b70a",
    "overlap_gap_application_dec27.md": "73c0755ff6ccb44c5aed0196ce2dcff814558b8f",
    "overlap_gap_edge_dec27.md": "a9648f6db277b196b701e4601edabf87703885ae",
    "overlap_gap_ward_uniform_dec27.md": "a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052",
    "overlap_gap_ward_uniform_review_dec27.md": "bfd90b7e632c33585a584610d981e4df5809077b",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_generation_dec26.md": "702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_older_fields_dec26.md": "9619a59c52f07cfea9d24405b46bfa1a675e0575",
    "overlap_schedule_operators_dec26.md": "5fdc4007b02847b5bae766d53876d553a19fee4e",
    "overlap_schedule_sectors_dec26.md": "6796a9758621aeedf3eb7ae0f3dc992f681d19de",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_schedule_symmetry_dec26.md": "3d37f7dc1b91786a7556e9a66f32785911267f97",
    "overlap_schedule_translations_dec26.md": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "overlap_stress_generators_dec26.md": "fab02bb6850cad013f7e8b148a10a9d72a59de5b",
    "overlap_supercharge_algebra_dec25.md": "5d6e73239bb2937d3225e85794f27910c7446791",
    "overlap_vacuum_energy_zero_dec26.md": "d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a",
}

counts = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    counts[name] += 1


def pins():
    for path, blob in PINS.items():
        data = (Path(__file__).resolve().parent / path).read_bytes()
        check("git blobs", sha1(b"blob %d\0" % len(data)+data).hexdigest() == blob)
        if path in ("overlap_gap_application_dec27.md", "overlap_gap_edge_dec27.md"):
            refs = re.findall(r"\]\(([^() :]+\.md)\)\n  \*\*([0-9a-f]{40})\*\*", data.decode())
            check("nonempty citation list", len(refs) >= 10)
            for source, pin in refs:
                check("inline source pins", PINS[source] == pin)


def comm(a, b, x, y):
    return a*b-(-1)**(x*y)*b*a


def supersymmetry():
    # Two exterior modes. Opposite spin rows use the adjoints.
    c = Matrix([[0, 1], [0, 0]])
    z = diag(1, -1)
    f = (kronecker_product(c, eye(2)), kronecker_product(z, c))
    sig = (c+c.T, -I*(c-c.T), z)
    for i, j in product(range(3), repeat=2):
        check("Clifford", sig[i]*sig[j]+sig[j]*sig[i] == 2*int(i == j)*eye(2))
    for i, j in product(range(2), repeat=2):
        check("exterior parity", comm(f[i], f[j].H, 1, 1) == int(i == j)*eye(4))
    # Use several inequivalent momentum subspaces and two invariant
    # vectors at once. Matrix elements between different subspaces
    # make each translation commutator test noncentral.
    blocks = [Matrix([[a, 0], [b+I*d, e]]) for a, b, d, e in
              ((1, 0, 0, 1), (2, 1, 0, 1), (1, 0, 2, 2), (1, 0, 0, 3))]
    bracket = [(B*B.H).expand() for B in blocks]
    for B, T in zip(blocks, bracket):
        H = T.trace()/2
        P = [(s*T).trace()/2 for s in sig]
        check("timelike determinant", H**2-sum(p*p for p in P) == B.det()**2 > 0)
    q = [diag(zeros(2), *[B[j, 0]*f[0]+B[j, 1]*f[1] for B in blocks]) for j in range(2)]
    trans = [diag(zeros(2), *[(s*T).trace()/2*eye(4) for T in bracket])
             for s in (eye(2), *sig)]
    N = trans[0].rows
    parity = [0, 0]+[0, 1, 1, 0]*len(blocks)
    sign = diag(*[(-1)**p for p in parity])
    for v in q:
        check("odd charge", sign*v == -v*sign)
        check("vacuum kernel", v[:, :2] == v.H[:, :2] == zeros(N, 2))
    for i, j in product(range(2), repeat=2):
        check("chiral bracket", comm(q[i], q[j], 1, 1) == zeros(N))
        target = sum((s[i, j]*p for s, p in zip((eye(2), *sig), trans)), zeros(N))
        check("spin-vector map", (comm(q[i], q[j].H, 1, 1)-target).expand() == zeros(N))
    trace = sum((comm(v, v.H, 1, 1) for v in q), zeros(N))
    check("spin trace", trace.expand() == 2*trans[0])
    for j in range(2, N):
        check("paired energy", any(v[i, j] != 0 and parity[i] != parity[j]
                                  and all(P[i, i] == P[j, j] for P in trans)
                                  for v in (*q, *[t.H for t in q]) for i in range(N)))
    for p in (0, 1):
        # An even or odd element with entries in every momentum pair.
        A = Matrix(N, N, lambda i, j: (3*i-2*j+1)*int(parity[i] ^ parity[j] == p))
        jac = {}
        for i, j in product(range(2), repeat=2):
            x, y = q[i], q[j].H
            first = comm(y, comm(x, A, 1, p), 1, 1-p)
            second = comm(x, comm(y, A, 1, p), 1, 1-p)
            jac[i, j] = (first+second).expand()
            target = comm(comm(y, x, 1, 1), A, 0, p).expand()
            check("Jacobi", jac[i, j] == target)
            check("wrong graded sign fails", (first-second).expand() != target)
        rows = [(jac[0, 0]+jac[1, 1])/2, (jac[0, 1]+jac[1, 0])/2,
                (jac[1, 0]-jac[0, 1])/(2*I), (jac[0, 0]-jac[1, 1])/2]
        for k, w in enumerate(rows):
            expected = comm(trans[k], A, 0, p)
            check("four commutators", w.expand() == expected != zeros(N))
            # Stress (2) and Sector (4) continue opposite spatial slots.
            euclidean = (-1 if k == 0 else -I)*w
            raised = (-1 if k == 0 else I)*euclidean
            lowered = (-1 if k == 0 else -I)*euclidean
            check("upper stress", raised.expand() == expected)
            check("covariant curl", lowered.expand() == (1 if k == 0 else -1)*expected)


def boosts():
    # Write w=exp(u), so cosh(u) and sinh(u) are rational.
    for a, b in product((1, 2, 5), (1, 3, 4)):
        E, x = Q(a+b, 2), Q(a-b, 2)
        for n, d in product(range(1, 8), repeat=2):
            w = Q(n, d)
            c, s = (w+1/w)/2, (w-1/w)/2
            F, y = c*E+s*x, s*E+c*x
            check("energy orbit", F*F-y*y == a*b and F > 0)
            check("two preimages", a*w*w-2*F*w+b == 0)
            check("critical double root", (y == 0) == (F*F == a*b))
            check("inverse boost", (c*F-s*y, c*y-s*F) == (E, x))


def words():
    # The numbers are transfer eigenvalues at a single time, not
    # excitation energies. The Gram matrices come from independent
    # sums of moments, including one singular redundant row.
    roots = [Rational(1, k) for k in range(2, 7)]
    z = symbols("z", real=True)
    for indices in combinations(range(len(roots)), 3):
        x = [roots[j] for j in indices]
        weight = [Rational(j+1, 7) for j in indices]
        def moment(n):
            return sum(w*y**n for w, y in zip(weight, x))
        V = Matrix(3, 3, lambda j, k: x[j]**k)
        gram = Matrix(3, 3, lambda j, k: moment(j+k))
        check("word Gram", gram == V.T*diag(*weight)*V and gram.is_positive_definite)
        for t in (1, 2, 5):
            transfer = Matrix(3, 3, lambda j, k: moment(j+k+t))
            check("reflected matrix", transfer == V.T*diag(
                *[w*y**t for w, y in zip(weight, x)])*V)
            check("three generalized roots", ((z*gram-transfer).det()
                - gram.det()*(z-x[0]**t)*(z-x[1]**t)*(z-x[2]**t)).expand() == 0)
            for k in (1, 2):
                check("proper subspace", (x[0]**t*gram[:k, :k]
                                         - transfer[:k, :k]).is_positive_definite)
            A = eye(3).row_join(Matrix([1, -2, 3]))
            K, M = A.T*gram*A, A.T*transfer*A
            check("null quotient", K.nullspace() == M.nullspace() == [Matrix([-1, 2, -3, 1])])
            for j in range(3):
                # Lagrange coefficients isolate the chosen channel.
                a, b = [u for i, u in enumerate(x) if i != j]
                v = Matrix([a*b, -a-b, 1])
                check("spectral isolation", transfer*v == x[j]**t*gram*v)
            # Subtracting only the chosen vacuum misses a second one.
            time = diag(1, 1, *[u**t for u in x])
            even = Matrix([0, 1, 1, 0, 0])
            odd = Matrix([0, 0, 1, 0, 0])
            check("vacuum contamination", even.dot(time*even)/even.dot(even) > x[0]**t)
            check("odd quotient", odd.dot(time*odd) == x[0]**t)
            for j in range(6):
                check("positive moments", moment(2*j+t) < x[0]**t*moment(2*j))
                check("monotone quotients", moment(2*j+t)*moment(2*j+2)
                      < moment(2*j+2+t)*moment(2*j))


if __name__ == "__main__":
    pins()
    supersymmetry()
    boosts()
    words()
    for label, n in counts.items():
        print(label, n)
    print("PASS", sum(counts.values()), "finite checks in", len(counts), "groups")
