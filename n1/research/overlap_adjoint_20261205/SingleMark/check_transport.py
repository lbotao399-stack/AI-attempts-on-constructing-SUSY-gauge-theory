"""Finite tests of Transport (1)-(4) and Symbols (2)-(4), exact arithmetic only."""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import runpy

import sympy as s

checks = Counter()
random = Random(3051583)


def check(name, value):
    if not value:
        raise ValueError(name)
    checks[name] += 1


def sample():
    return s.Rational(random.randrange(-7, 8), random.randrange(1, 9))


def frame(n):
    # Includes changes between fields with different counts but the same parity.
    return s.eye(n) + s.Matrix(n, n, lambda i, j: sample() if i < j else 0)


def tag(degrees, z):
    return s.diag(*(z**n for n in degrees))


def parts(matrix, incoming, outgoing):
    def select(sign):
        return s.Matrix(matrix.rows, matrix.cols, lambda i, j:
                        matrix[i, j] if sign*(outgoing[i]-incoming[j]) > 0 else 0)
    return select(-1), select(1)


def mixed():
    negative_controls = 0
    for flip in (0, 1):
        src = [flip+i for i in (0, 2, 2, 4)]
        mid = [1-flip+i for i in (0, 0, 2, 4, 6)]
        dst = [1-flip+i for i in (0, 2, 2, 4)]
        for _ in range(5):
            X, Y, Z = frame(4), frame(5), frame(4)
            # Two microscopic matrices with strictly -1 and +1 velocity degrees.
            op = [s.Matrix(5, 4, lambda i, j: sample() if mid[i]-src[j] == d else 0)
                  for d in (-1, 1)]
            post = s.Matrix(4, 5, lambda i, j: sample())
            pre = s.Matrix(4, 4, lambda i, j: sample())
            e = [sample() for _ in range(6)]
            q = 1+sum(e)
            check("nontrivial velocity", q not in (0, 1))
            L, G = [post*A*pre for A in op]
            current = -(L+q*G)
            low, high = parts(current, src, dst)
            delta = parts(L, src, dst)[1]/q-parts(G, src, dst)[0]
            check("separate allocation", L-q*delta == -low and G+delta == -high/q)
            b = [s.Matrix(4, 4, lambda i, j: sample()) for _ in e]
            changed = [v-a*delta for v, a in zip(b, e, strict=True)]
            check("six ordered terms", sum(changed, s.zeros(4))+low+high/q
                  == sum(b, s.zeros(4))-L-G)
            # The count operator must be conjugated, too.
            naive = parts(Z*current*X.inv(), src, dst)[0]
            if naive != Z*low*X.inv():
                negative_controls += 1
            # A noncommuting inverse for the detector system.
            detector = frame(4).T
            for z in map(s.Rational, (2, -2, 3, -3, 4, -4, 5, -5)):
                S, M, T = tag(src, z), tag(mid, z), tag(dst, z)
                for A, degree in zip(op, (-1, 1), strict=True):
                    check("velocity", M*A*S.inv() == z**degree*A)
                    a = (Z*T)*post*(Y*M).inv()
                    d = (Y*M)*A*(X*S).inv()
                    p = (X*S)*pre*(X*S).inv()
                    check("internal cancellation", a*d*p == Z*T*post*A*pre*S.inv()*X.inv())
                change = X*S*X.inv()
                out = Z*T*Z.inv()
                bmap = Y[:4, :4]
                tagged = out*(Z*current*X.inv())*change.inv()
                recovered = (bmap*detector*out.inv()).inv()*bmap*detector*Z*current*X.inv()*change.inv()
                check("detector inverse", recovered == tagged)
                # Coefficient projections after changing coordinates.
                joined = Z.inv()*tagged*X
                lo, hi = parts(joined, src, dst)
                check("mixed lower", Z*lo*X.inv() == out*Z*low*X.inv()*change.inv())
                check("mixed upper", Z*hi*X.inv() == out*Z*high*X.inv()*change.inv())
                check("full current", lo+hi == joined)
    check("naive recount fails in both parities", negative_controls == 10)


def coordinates():
    # Normal-coordinate transfer for every monomial profile through degree 10.
    def fall(n, k):
        return 0 if k > n else comb(n, k)*s.factorial(k)
    for i, j, r in product(range(11), repeat=3):
        original = fall(j, r)
        new = sum((-1)**k*comb(r, k)*fall(i, k)*fall(i+j-k, r-k)
                  for k in range(r+1) if k <= i)
        check("normal derivative transfer", new == original)
    # Cyclic extraction computed in Q[z]/(z^n-1) including both endpoints.
    for b in range(1, 33):
        for m in range(-b, b+1):
            for j in range(-b, b+1):
                check("finite Fourier filter", ((m-j) % (2*b+1) == 0) == (m == j))
        check("undersampling aliases", (b-(-b)) % (2*b) == 0)


def jets():
    lib = runpy.run_path(str(Path(__file__).with_name("check_bilinears.py")))
    gamma, c, chir = lib["spin_basis"]()
    planes = list(combinations(range(4), 2))
    for i, j in planes:
        biv = gamma[i]*gamma[j]
        check("spin transpose", (biv*c.inv()).T == biv*c.inv())
        for a in range(4):
            # f = epsilon^T C. Compare the microscopic velocity of X
            # with the normalized negative shell on the full spin frame.
            f = s.eye(4)[a, :]
            eps = (f*c.inv()).T
            check("gluino sign", 2*biv*eps/4 == -(biv*c.inv())[a, :].T/2)
            for k in range(4):
                for b in range(4):
                    # Affine spinor jet: two symmetric endpoint samples per edge.
                    def link(mu, x):
                        return (x[k]+s.Rational(int(mu == k), 2))*gamma[mu][a, b]
                    def square(h, l):
                        v = s.eye(4)
                        base = h*v[i, :]+l*v[j, :]
                        return (link(i, base)+link(j, base+v[i, :])
                                -link(i, base+v[j, :])-link(j, base))
                    literal = sum(square(h, l) for h, l in product((-1, 0), repeat=2))/4
                    shell = int(i == k)*gamma[j][a, b]-int(j == k)*gamma[i][a, b]
                    check("four clovers", literal == shell)
    # Dirac-compatible opposite Weyl derivative. Gamma_4 is invertible.
    for parity in (1, -1):
        same = (s.eye(4)+parity*chir)/2
        other = s.eye(4)-same
        for a in range(4):
            if not same[a, a]:
                continue
            for rho in range(4):
                if not same[rho, rho]:
                    continue
                joint = 0
                for i, j in planes:
                    # A fixed component of the opposite two-form and its variation.
                    for u, v in product(range(4), repeat=2):
                        if not other[u, u] or not other[v, v]:
                            continue
                        def value(rows):
                            return sum((gamma[k]*gamma[l])[u, v]*rows[k, l]
                                       for k, l in planes)
                        # Symmetric product of commuting independent curvature jets.
                        h = {(k, l): int((i, j) == (k, l)) for k, l in planes}
                        if not value(h):
                            continue
                        first = [((gamma[k]*gamma[l])*c.inv())[a, rho]
                                 for k, l in planes]
                        check("nonzero curvature factor", any(first))
                        second = []
                        for tick, b in product(range(3), range(4)):
                            if not other[b, b]:
                                continue
                            d = [int(k == tick)*s.eye(4)[:, b] for k in range(3)]
                            d.append(-gamma[3]*gamma[tick]*d[tick])
                            check("Dirac jet", sum((g*p for g, p in zip(gamma, d, strict=True)),
                                                 s.zeros(4, 1)) == s.zeros(4, 1))
                            second.append(value({(k, l): (gamma[l]*d[k]-gamma[k]*d[l])[a, 0]
                                                 for k, l in planes}))
                        if any(second):
                            joint += 1
                check("one generator sees both", joint > 0)


if __name__ == "__main__":
    mixed()
    coordinates()
    jets()
    print("PASS", sum(checks.values()), dict(checks))
