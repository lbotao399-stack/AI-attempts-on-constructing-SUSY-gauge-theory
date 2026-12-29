"""Endpoint counts, derivative placement and common measured coefficient tests."""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("measured", Path(__file__).resolve().parents[1] / "check_measured.py")
m = module_from_spec(spec)
spec.loader.exec_module(m)
counts = Counter()


def check(tag, condition):
    if not condition:
        raise AssertionError(tag)
    counts[tag] += 1


def cuts():
    # Use scaled exponents, retaining the width of the fermionic member
    # of a mixed two-cycle. h=M^(i/d) runs through both sides of M^(3/4).
    for d in range(1, 121):
        for i in range(d+1):
            check("mixed two-cycle", min(4*i-3*d, 3*d-4*i) <= 0)
    for k, f in product(range(1, 32), range(32)):
        if k+f < 3:
            continue
        if not f:
            exponent = 4*(4+k-1-2*k)
        else:
            exponent = 4*k+f-2*f-8*max(1, k-1)
        check("long cycles", exponent <= 0)
    # Positive six-run paths with two overlapping cells across a seam.
    # The four coordinate lengths include zero, and the cell widths differ.
    period = 128

    def distance(v, w):
        return max(min((x-y) % period, (y-x) % period) for x, y in zip(v, w))

    def walk(origin, v, p):
        x, y, z, t = v
        steps = [y, z, max(0, x-p), max(0, t-p), min(p, x), min(p, t)]
        pt = list(origin)
        out = [tuple(pt)]
        for i, d in zip((1, 2, 0, 3, 0, 3), steps):
            for _ in range(d):
                pt[i] = (pt[i]+1) % period
                out.append(tuple(pt))
        return out

    def near(x, path):
        return any(distance(x, y) <= 1 for y in path)

    qualified = crossed = 0
    for p in (1, 2, 4):
        a = [walk((126, 0, 0, 0), v, p) for v in product(range(4), repeat=4)]
        b = [walk((127, 0, 1, 0), v, p) for v in product(range(3), repeat=4)]
        for u, v in product(a, b):
            if near(u[-1], v) and near(v[-1], u):
                qualified += 1
                crossed += (u[-1][0] < u[0][0])
                check("reciprocal terminal distance", distance(u[-1], v[-1]) <= 1)
    check("seam cases", 0 < crossed < qualified)


def differences():
    # On a signed torus vary each lifted test and the incidence mask.
    # Central difference units are 2a=1. The event is common to all slots.
    defects = 0
    for length in range(1, 5):
        n = 4
        points = tuple(product(range(n), repeat=length))
        ids = {x: i for i, x in enumerate(points)}
        zero = (0,)*len(points)

        def add(A, B):
            return tuple(x+y for x, y in zip(A, B))

        def minus(A, B):
            return tuple(x-y for x, y in zip(A, B))

        def times(A, B):
            return tuple(x*y for x, y in zip(A, B))

        def lift(x, i, h):
            v = list(x)
            v[i] += h
            sign = 1 if 0 <= v[i] < n else -1
            v[i] %= n
            return sign, ids[tuple(v)]

        shifts = [[(lift(x, i, 1), lift(x, i, -1)) for x in points] for i in range(length)]

        @lru_cache(None)
        def delta(i, v):
            return tuple(s*v[k]-t*v[l] for (s, k), (t, l) in shifts[i])

        def diff(S, v):
            for i in S:
                v = delta(i, v)
            return v

        def subsets(S):
            return (c for l in range(len(S)+1) for c in combinations(S, l))

        S = tuple(range(length))
        source = tuple(2+sum((q+3)*z**2 for q, z in enumerate(x)) for x in points)
        B = tuple(1+sum(x)**2 for x in points)
        G = tuple(int(0 not in x) for x in points)
        GB = times(G, B)

        def comm(C, v, indices):
            if not indices:
                return times(C, v)
            j, *tail = indices
            return minus(comm(C, delta(j, v), tail), delta(j, comm(C, v, tail)))

        for i in S:
            q = comm(GB, source, [i])
            unc = times(G, comm(B, source, [i]))
            defects += q != unc
            check("separate mask term", q == add(unc, comm(G, times(B, source), [i])))
            for x in points:
                (a, k), (b, l) = shifts[i][ids[x]]
                v = (a*(GB[ids[x]]-GB[k])*source[k]
                     - b*(GB[ids[x]]-GB[l])*source[l])
                check("both shifted evaluations", v == q[ids[x]])

        for C in (B, G, GB, (1,)*len(points)):
            # 0 selects R, 1 selects -P on the output difference,
            # 2 selects P on the input difference. Retain literal positions.
            raw = {}
            for mode in product(range(3), repeat=length):
                remaining, out, inp = (tuple(i for i in S if mode[i] == m0)
                                       for m0 in range(3))
                term = diff(out, times(C, diff(inp, source)))
                op = minus if len(out) % 2 else add
                raw[remaining] = op(raw.get(remaining, zero), term)
            for T in subsets(S):
                j = tuple(i for i in S if i not in T)
                check("all placements by literal set", raw[T] == comm(C, source, j))
                if C == (1,)*len(points):
                    check("untouched labels", raw[T] == (zero if j else source))
    check("missing mask term detected", defects > 0)


def measurement():
    # Formula (11) is a twisted product law before coefficient extraction.
    # Include the mixed ranks, two orderings and nontrivial physical profiles.
    bad = 0
    for rank in (0, 2, 4):
        F = m.Fixture(rank)
        for x, y in product(range(16), repeat=2):
            P, Q = (1+m.t)*m.basis(x), (m.s+2)*m.basis(y)
            lhs = F.M(P*Q)
            check("ordered shifted local field", lhs == F.subst(P, F.words)*F.M(Q))
            # One explicit negative control per rank suffices.
            if x == y == 0:
                bad += lhs != F.M(P)*F.M(Q)
    check("duplicated measurement detected", bad == 3)


if __name__ == "__main__":
    cuts()
    differences()
    measurement()
    for name, n in counts.items():
        print(f"{name}: {n}")
    print("PASS", sum(counts.values()), "exact comparisons")
