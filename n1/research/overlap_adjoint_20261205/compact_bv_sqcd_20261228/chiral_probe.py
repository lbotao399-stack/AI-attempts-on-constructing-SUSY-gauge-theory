"""Construct the finite chiral probes of compact_response.md.

The first input lists simple factors and nonnegative integral instanton
numbers, the second lists ['paired' or 'real', copies, labels per factor].
Use [] for a trivial factor, numbering factors and blocks from zero.

  python3 -I -B chiral_probe.py '[["A2",1],["A1",1]]' \
    '[["paired",1,[1,0],[1]], ["real",1,[],[2]]]'

With --indices, pass the nonnegative half-indices A of all simple factors
and [half-index L, adjacent factor numbers] for each real matter block.
This also permits a U(1) charge contribution to L. The user must check
the global group, descent and index data in this mode.

  python3 -I -B chiral_probe.py --indices '[3,2]' '[[1,[0]], [4,[1]]]'
"""
import argparse
from collections import deque
import json
from math import prod
from pathlib import Path
from runpy import run_path


def count(x):
    if not isinstance(x, int) or isinstance(x, bool) or x < 0:
        raise ValueError("indices and copy counts must be nonnegative integers")
    return x


def plan(adjoint, matter):
    """Return a maximum integer pairing, its min cut and both insertions."""
    A = [count(a) for a in adjoint]
    L, edges = [], []
    n, m = len(A), len(matter)
    for ell, indices in matter:
        L.append(count(ell))
        e = sorted(set(count(i) for i in indices))
        if e and e[-1] >= n:
            raise ValueError("simple factor number out of range")
        edges.append(e)

    # source -> simple factors -> matter blocks -> sink
    s, t = n+m, n+m+1
    residual = [{} for _ in range(t+1)]

    def edge(i, j, value):
        residual[i][j] = value
        residual[j][i] = 0

    for i, a in enumerate(A):
        edge(s, i, a)
    big = sum(A)+sum(L)+1
    for j, (ell, e) in enumerate(zip(L, edges)):
        edge(n+j, t, ell)
        for i in e:
            edge(i, n+j, big)

    total = 0
    while True:
        parent = {s: None}
        q = deque([s])
        while q and t not in parent:
            i = q.popleft()
            for h, available in residual[i].items():
                if available and h not in parent:
                    parent[h] = i
                    q.append(h)
        if t not in parent:
            break
        path = []
        j = t
        while j != s:
            path.append((parent[j], j))
            j = parent[j]
        delta = min(residual[i][j] for i, j in path)
        total += delta
        for i, j in path:
            residual[i][j] -= delta
            residual[j][i] += delta

    S = [i for i in range(n) if i in parent]
    T = [i for i in range(n) if i not in parent]
    N = [j for j in range(m) if n+j in parent]
    u, v = sum(A)-total, sum(L)-total
    if total != sum(A[i] for i in T)+sum(L[j] for j in N):
        raise ArithmeticError("min cut check failed")
    pairs = [[residual[n+j].get(i, 0) for j in range(m)] for i in range(n)]
    return {"adjoint_half_indices": A, "scalar_powers": L,
            "paired_units_by_row": pairs, "positive_factors": S,
            "neighbor_blocks": N, "negative_factors": T,
            "positive_bilinears": u, "negative_bilinears": v,
            "first_yukawa_degree": 2*sum(L)}


def simple_product(factors, matter):
    """Basic instanton classes for products of simply connected simple groups."""
    Simple = run_path(str(Path(__file__).with_name("lie_data.py")))["Simple"]
    groups, instantons = [], []
    for name, k in factors:
        groups.append(Simple(name))
        instantons.append(count(k))
    if not groups:
        raise ValueError("provide at least one simple factor, or use --indices")
    A = [int(g.hdual)*k for g, k in zip(groups, instantons)]
    data = []
    for kind, copies, *weights in matter:
        if kind not in ("paired", "real") or not count(copies):
            raise ValueError("choose paired or real, then a positive number of copies")
        if len(weights) != len(groups):
            raise ValueError("one highest weight per simple factor is required")
        reps = [g.irrep([0]*g.rank if w == [] else w) for g, w in zip(groups, weights)]
        if kind == "real":
            if (any(r.reality == "complex" for r in reps)
                    or sum(r.reality == "quaternionic" for r in reps) % 2):
                raise ValueError("unpaired tensor product does not have real type")
        dim = prod(r.dimension for r in reps)
        index = sum(k*r.trace_index*(dim//r.dimension) for k, r in zip(instantons, reps))
        index *= copies*(2 if kind == "paired" else 1)
        if index % 2:
            raise ArithmeticError("odd index for a real matter block")
        data.append([index//2, [i for i, r in enumerate(reps) if r.trace_index]])
    return plan(A, data)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--indices", action="store_true", help="supply half-indices directly")
    cli.add_argument("factors", type=json.loads)
    cli.add_argument("matter", type=json.loads)
    args = cli.parse_args()
    try:
        result = (plan if args.indices else simple_product)(args.factors, args.matter)
    except (ValueError, TypeError, AttributeError) as exc:
        cli.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
