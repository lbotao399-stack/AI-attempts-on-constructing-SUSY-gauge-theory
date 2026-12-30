"""Exact finite checks for degree.md. The index and compactness inputs are analytic."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt, prod
from random import Random
import json
import sympy as sp


def pf(x):
    return x[0]*x[5] - x[1]*x[4] + x[2]*x[3]


def lifts():
    counts = {}
    for b in product((0, 1), repeat=6):
        h = pf(b) % 2
        # Choose signs independently by enumeration, before raising the Pfaffian.
        m = next(list(v) for v in product(*[(-1, 1) if bit else (0,) for bit in b])
                 if pf(v) == h)
        if any(b):
            i = b.index(1)
            for k in range(1, 5):
                w = m.copy()
                w[5-i] += (1, -1, 1, 1, -1, 1)[i] * m[i] * 2*k
                assert pf(w) == h+2*k and tuple(z % 2 for z in w) == b
                assert max(map(abs, w)) <= 1+2*k
                if k == 1:
                    target = pf(w)
        else:
            # Cartan seed at N >= 96. The sharper r=2 zero-class seed is nonabelian.
            w = (2, 0, 0, 0, 0, 2)
            assert tuple(z % 2 for z in w) == b and pf(w) == 4
            target = 4
        counts[target] = counts.get(target, 0) + 1
    assert counts == {2: 35, 3: 28, 4: 1}
    n = 96
    # A plane component of the superposed phase, in units 2*pi/n^2.
    # Off-plane differences vanish because it only uses that coordinate pair.
    curls = 0
    for z, x, y in product(range(-3, 4), range(n), range(n)):
        def edge_i(Y):
            return -n*z*Y*int(x == n-1)

        def edge_j(X):
            return z*X

        curl = edge_i(y) + edge_j((x+1) % n) - edge_i((y+1) % n) - edge_j(x)
        assert curl == z*(1-n*n*int(x == y == n-1))
        curls += 1
    rho = Q(1, 10**6)
    defect = Q(22, 7)*6/n**2
    assert defect/2+4*rho < Q(1, 960)
    assert defect < Q(1, 60) and (4*defect)**2 < 1-30*defect
    return {"cartan_label_counts_by_half_index": counts, "N": n, "plane_curls": curls,
            "fundamental_chord_bound": str(defect/2+4*rho)}


def paired_minors():
    # Round the absolute Gaussian determinants upward on a 2^-60 mesh.
    rng = Random(1655)
    checked = 0
    for k in range(1, 6):
        for r in range(1, k+1):
            for kind in ("coordinate", "mixed", "deficient"):
                Y = sp.eye(2*r, 2*k) if kind == "coordinate" else sp.Matrix(
                    2*r, 2*k, lambda _i, _j: rng.randint(-5, 5)+sp.I*rng.randint(-5, 5))
                if kind == "deficient":
                    Y[0, :] = Y[1, :]
                bound2 = int((Y*Y.H).det(method="domain-ge").expand())
                total = 0
                for pairs in combinations(range(k), r):
                    cols = [2*i+j for i in pairs for j in range(2)]
                    det = Y[:, cols].det(method="domain-ge").expand()
                    q = int(sp.expand(det*sp.conjugate(det))) << 120
                    a = isqrt(q)
                    total += a + (a*a < q)
                if r == k:
                    # Only one determinant, so use exact squares.
                    assert q == bound2 << 120
                else:
                    assert total**2 <= bound2 << 120
                checked += 1
    return checked


def envelopes():
    # Synthetic paired spectra include zero slots and unit pairs.
    cases = 0
    K = 12
    for length in range(6):
        for u in combinations_with_replacement([Q(1, 25), Q(4, 9), Q(9, 16), Q(16, 25)], length):
            for s in range(K-2*length+1):
                coeff = {s: Q(1)}
                for v in u:
                    updated = {}
                    for j, x in coeff.items():
                        updated[j] = updated.get(j, 0) + v*x
                        updated[j+2] = updated.get(j+2, 0) + (1-v)*x
                    coeff = updated
                assert sum(coeff.values()) == 1 and min(coeff) == s
                sq_pairs = [0]*s + [v for v in u for _ in range(2)] + [1]*(K-s-2*length)
                mass = Q(2, 7)
                p = sum(x*mass**j for j, x in coeff.items())

                def S(a):
                    return sum(x for j, x in coeff.items() if j <= a)

                # Compare every coefficient of (1b), preserving repeated pairs.
                poly = [1]
                for v in sq_pairs:
                    poly = [v*x+y for x, y in zip(poly+[0], [0]+poly)]
                predicted = [0]*(K+1)
                for j, x in coeff.items():
                    for k, y in coeff.items():
                        assert (j+k) % 2 == 0
                        t = (j+k)//2
                        for b in range(t, K+1):
                            predicted[b] += x*y*comb(K-t, b-t)
                assert poly == predicted
                last = 0
                for r in range(K+1):
                    a = r-(r-s) % 2
                    G2 = S(a)*S(2*r-a)
                    scalar = sum(x*comb(K-j, r-j) for j, x in coeff.items() if j <= r)
                    assert (scalar > 0) == (G2 > 0) == (s <= r)
                    assert prod(sq_pairs[r:]) <= G2 <= S(a) <= 1
                    assert last <= G2 and mass**a * G2 <= p
                    last = G2
                    cases += 1
    return cases


def toron():
    # All N=2 color-momentum blocks, with the signed adjoint phases computed
    # from the fundamental diagonal SU(2) entries. For each phase test the
    # two-site shift eigenvectors and all four-spin Wilson and overlap squares.
    I = sp.I
    eye, z = sp.eye(2), sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
    gamma = [sp.BlockMatrix([[z, -I*p], [I*p, z]]).as_explicit() for p in pauli]
    gamma.append(sp.BlockMatrix([[z, eye], [eye, z]]).as_explicit())
    chir = sp.diag(1, 1, -1, -1)
    assert prod(gamma) == chir
    ans = {}
    for label in [0, 3, 10, 100]:
        # label=0 denotes t=0, otherwise tan(t/4)=1/label.
        w = (label-I)**2 / (label**2+1) if label else sp.Integer(1)
        q = [-I*w, -I, -I, -I]
        assert all(sp.expand(a*sp.conjugate(a)) == 1 for a in q)
        u = 0 if label == 0 else sp.Rational(1, 1+label**2)
        small = 0
        blocks = 0
        for charge in [0, 1, -1]:
            phases = []
            for i, a in enumerate(q):
                # Conjugation on H, E12, E21 has eigenvalues 1, a^2, a^(-2).
                signed = sp.expand(-a**(2*charge))
                root = I if charge == 0 else sp.expand(w**charge) if i == 0 else 1
                T = sp.Matrix([[0, 1], [signed, 0]])
                F = sp.Matrix([[1, 1], [root, -root]])
                assert (F.H*F-2*eye).applyfunc(sp.expand) == z
                assert (T*F-F*sp.diag(root, -root)).applyfunc(sp.expand) == z
                phases.append((root, -root))
            for p in product(*phases):
                b = 3-sum(map(sp.re, p))
                r2 = b*b+sum(sp.im(x)**2 for x in p)
                A = b*sp.eye(4) + sum((I*sp.im(x)*g for x, g in zip(p, gamma)), sp.zeros(4))
                H = chir*A
                assert (H-H.H).applyfunc(sp.expand) == sp.zeros(4)
                assert (H*H-r2*sp.eye(4)).applyfunc(sp.expand) == sp.zeros(4)
                D = (sp.eye(4)+chir*H/sp.sqrt(r2))/2
                v = (1+b/sp.sqrt(r2))/2
                assert (D.H*D-v*sp.eye(4)).applyfunc(sp.expand) == sp.zeros(4)
                if b < 0:
                    assert v == u
                    small += 4
                else:
                    assert v >= sp.Rational(1, 2)
                blocks += 1
        assert small == 8 and blocks == 48
        ans[label] = {"slots": 4*blocks, "nullity": small if u == 0 else 0,
                      "min_singular_squared": str(u),
                      "best_two_row_ratio_squared": None if not u else int(1/u)}
    return ans


def moments():
    # Three gauge atoms for each parity. The two higher strata go undetected
    # in the p_h measure. The second-moment limits use the *raw* scalar L^a/a!.
    m = sp.Symbol("m")
    results = []
    for h in (0, 1):
        weights = [2, 5, 7]
        p = [m**(h+2*j)*(j+1+(3-j)*m**2)/4 for j in range(3)]
        z = sp.expand(sum(w*f for w, f in zip(weights, p)))
        zh = z.coeff(m, h)
        for k in (1, 2):
            a = h+2*k
            L = [sum(sp.expand(f).coeff(m, j)*comb(12-j, a-j) for j in range(a+1)) for f in p]
            moment = z/zh**2 * sum(w*l*l/f for w, l, f in zip(weights, L, p))
            limit = sp.limit(m**(a-h)*moment, m, 0, dir="+")
            assert limit == weights[k]*sp.expand(p[k]).coeff(m, a)/zh
            results.append([h, a, str(limit)])
    return results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so assertions remain active")
    print(json.dumps({"lifts": lifts(), "rational_degree_cases": envelopes(),
                      "complex_paired_arrays": paired_minors(),
                      "toron_N2": toron(), "synthetic_scaled_moments": moments()}, sort_keys=True))
