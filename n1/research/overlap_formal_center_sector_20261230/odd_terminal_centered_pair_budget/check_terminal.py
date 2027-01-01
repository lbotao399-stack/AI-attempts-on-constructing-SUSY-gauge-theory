"""Finite trial of the terminal graph and the signed connected tree extraction."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial
import json
import sympy as sp


def graph():
    P0 = sp.diag(1, 1, 1, 1, 0, 0, 0, 0)
    I = sp.eye(8)
    pm = I-P0
    gamma = P0-pm
    R = sp.Rational
    out = []
    for mismatch in (1, -1):
        # Paired occupied plane with either a missing plus or an extra minus.
        X = sp.zeros(8)
        X[4, 0] = X[5, 1] = 1
        Z = sp.diag(0, 0, 1, 1, 0, 0, 0, 0) if mismatch == 1 else sp.diag(
            0, 0, 0, 0, 0, 0, 1, 1)
        F0 = P0-mismatch*Z
        for a, b in [(R(4, 3), R(3, 7)), (R(-1, 7), R(1, 100))]:
            def occupied(t):
                A = ((I+t*X)*F0).columnspace()
                W = sp.Matrix.hstack(*A)
                return W*(W.T*W).inv()*W.T
            P = occupied(a)
            Cp = (I-P)*b*X*P
            assert Cp*Cp == sp.zeros(8)
            W = (I+Cp)*sp.Matrix.hstack(*P.columnspace())
            P1 = W*(W.T*W).inv()*W.T
            D = pm+gamma*P1
            inv = D.pinv()
            Y = pm*inv*P0
            assert D*inv == inv*D == I-Z
            assert F0*Y == Y.T*F0 == Y**2 == sp.zeros(8)
            assert Y*F0 == Y
            assert occupied(Y[4, 0]) == P1
            Ycon = P*(I+Y)*F0*(I-Y)*(I-P)
            assert Ycon == P*(F0+Y)*(I-P)
            assert Ycon == -P*(I+Y)*(I-F0)*(I-Y)*(I-P)
            # Exact two-sided residual identities with noncommuting choices.
            T = (I+X.T)/7
            H = (I-X)/11
            E = I-H-T*D
            assert (I-E)*inv == T*(I-Z)+H*inv
            assert Ycon != P1*(F0+Y)*(I-P1)
            out.append(str(Y[4, 0]))
    return out


def matchings(seq):
    if not seq:
        yield 1, ()
        return
    for i in range(1, len(seq)):
        for sign, rest in matchings(seq[1:i]+seq[i+1:]):
            yield sign*(-1)**(i-1), ((seq[0], seq[i]),)+rest


def union(n, selected):
    c = list(range(n))
    for a, b in selected:
        i, j = c[a], c[b]
        c = [i if k == j else k for k in c]
    return c


@lru_cache(None)
def tree_mass(n, edges):
    # Sum the path-minimum integrals for every spanning tree, retaining
    # edge identity even for parallel edges.
    total = F(0)
    for tree in permutations(range(len(edges)), n-1):
        if len(set(union(n, [edges[i] for i in tree]))) != 1:
            continue
        # Sorted tree times t1>...>t_{n-1}. Each non-tree edge gets
        # the time of the first prefix connecting its endpoints.
        powers = [0]*(n-1)
        for k, (u, v) in enumerate(edges):
            if k in tree:
                continue
            for j in range(n-1):
                comp = union(n, [edges[i] for i in tree[:j+1]])
                if comp[u] == comp[v]:
                    powers[j] += 1
                    break
        denom, exponent = 1, 0
        for p in reversed(powers):
            exponent += p+1
            denom *= exponent
        total += F(1, denom)
    assert total == int(len(set(union(n, edges))) == 1)
    return total


def signed():
    def value(i, j):
        if i == j:
            return 0
        if i > j:
            return -value(j, i)
        return 1+(i**2+5*i*j+3*j) % 13

    def moment(vertices, forest=False):
        slots = [(i, j) for i, I in enumerate(vertices) for j in I]
        res = F(0)
        for sign, pairs in matchings(slots):
            v = sign
            edges = []
            for (i, a), (j, b) in pairs:
                v *= value(a, b)
                if i != j:
                    edges.append((i, j))
            if forest:
                v *= tree_mass(len(vertices), tuple(sorted(edges)))
            res += v
        return res

    def blocks(n):
        if n == 0:
            yield ()
        else:
            for part in blocks(n-1):
                yield part+((n-1,),)
                for i in range(len(part)):
                    yield part[:i]+(part[i]+(n-1,),)+part[i+1:]

    fixtures = [((0, 1),)*k for k in range(1, 6)]
    fixtures.extend([((0, 1, 3, 6), (4, 5), (2, 7), (3, 6)),
                     ((0, 2, 3, 4), (4, 6, 1, 7), (1, 2)),
                     ((0, 1), (2, 3), (4, 5), (6, 7)),
                     ((), (1, 3), (3, 4)), ((),)])
    out = []
    for vertices in fixtures:
        cumulant = F(0)
        for part in blocks(len(vertices)):
            z = (-1)**(len(part)-1)*factorial(len(part)-1)
            for block in part:
                z *= moment(tuple(vertices[j] for j in block))
            cumulant += z
        assert cumulant == moment(vertices, True)
        out.append(str(cumulant))
    assert moment(((0, 1), (0, 1))) == 0 and out[1] != "0"
    return out


def sorting():
    # Opposite steps cancel after sorting. Count cross-axis swaps only.
    checks = 0
    for u in product(range(-1, 2), repeat=4):
        for v in product(range(-2, 3), repeat=4):
            actual = sum(abs(u[j]*v[i]) for i, j in combinations(range(4), 2))
            assert actual <= sum(map(abs, u))*sum(map(abs, v))
            for i in range(4):
                assert abs(u[i]+v[i]) == abs(u[i])+abs(v[i])-(
                    2*min(abs(u[i]), abs(v[i])) if u[i]*v[i] < 0 else 0)
            checks += 1
    return checks


print(json.dumps({"graphs": graph(), "cumulants": signed(),
                  "tree_keys": tree_mass.cache_info().currsize,
                  "ordered_swaps": sorting()}, sort_keys=True, separators=(",", ":")))
