"""The fans d_n on multi-trace words for SU(N), with N kept as a symbol. Exact rational arithmetic.

A matrix letter is (parity, (i, j)): b or c, with ordinary derivatives. A word is a tuple of cyclic traces.
The basis t_a is orthonormal with [t_b, t_c] = f_{abc} t_a and tr t_a t_b = -k delta_ab. A coefficient is a dict {power of N: rational}
in units k = 1, so d_n carries k^n and each closed index loop a factor N.
"""

import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan_moment  # noqa: E402
from pure_bf import add, split, sub  # noqa: E402

B, C, T = 0, 1, 2


def normal(traces):
    """Canonical representative of a product of traces of graded letters, with its sign. None if it is zero."""
    sign, items = 1, []
    for t in traces:
        if len(t) == 1:
            return None                      # traceless letters
        best = None
        for r in range(len(t)):
            moved, stay = t[:r], t[r:]
            s = -1 if sum(x[0] for x in moved) % 2 and sum(x[0] for x in stay) % 2 else 1
            w = stay+moved
            if best is None or w < best[0]:
                best = (w, s)
            elif w == best[0] and s != best[1]:
                return None
        items.append(best[0])
        sign *= best[1]
    odd = [sum(x[0] for x in t) % 2 for t in items]
    for i in range(len(items)):              # insertion sort with signs
        j = i
        while j and items[j-1] > items[j]:
            items[j-1], items[j] = items[j], items[j-1]
            if odd[j-1] and odd[j]:
                sign = -sign
            odd[j-1], odd[j] = odd[j], odd[j-1]
            j -= 1
    for i in range(len(items)-1):
        if items[i] == items[i+1] and odd[i]:
            return None
    return tuple(items), sign


def put(out, traces, power, value):
    got = normal(traces)
    if got is None or not value:
        return
    word, sign = got
    slot = out.setdefault(word, {})
    slot[power] = slot.get(power, 0)+sign*value
    if not slot[power]:
        del slot[power]
        if not slot:
            del out[word]


def contract(traces):
    """Sum over all pairs (T, a) ... (T, a) with sum_a t_a x t_a = -P. The 1/N term drops out because one of the two sits in a commutator.

    Returns a list of (sign, power of N, traces). T carries no parity.
    """
    stack, done = [(1, 0, traces)], []
    while stack:
        sign, power, ts = stack.pop()
        where = defaultdict(list)
        for i, t in enumerate(ts):
            for j, x in enumerate(t):
                if x[0] == T:
                    where[x[1]].append((i, j))
        if not where:
            done.append((sign, power+sum(not t for t in ts), tuple(t for t in ts if t)))
            continue
        (i, j), (k, l) = where[min(where)]
        if i == k:                           # tr(X t Y t Z) -> tr(X Z) tr(Y)
            t = ts[i]
            x, y = t[:j]+t[l+1:], t[j+1:l]
            s = -1 if par(y) and par(t[l+1:]) else 1     # Y moves past Z
            stack.append((-sign*s, power, ts[:i]+(x, y)+ts[i+1:]))
        else:                                # tr(X t) tr(Y t) -> tr(X Y); k > i
            t, u = ts[i], ts[k]
            y = u[l+1:]+u[:l]
            s = -1 if par(u[l+1:]) and par(u[:l]) else 1
            # bring trace k next to trace i, then its letters to the place j of trace i
            if par(y) and sum(par(v) for v in ts[i+1:k]) % 2:
                s = -s
            if par(y) and par(t[j+1:]):
                s = -s
            stack.append((-sign*s, power, ts[:i]+(t[:j]+y+t[j+1:],)+ts[i+1:k]+ts[k+1:]))
    return done


def par(t):
    return sum(x[0] == C for x in t) % 2


@cache
def nested(order):
    """The letter at the last path position becomes [y, [...[[x, t_1], t_2]..., t_n]], here as signed words in x, y and 0..n-1.

    x is the output c, y the other output. The caller adds the sign of y passing x.
    """
    words = [(1, ("x",))]
    for a in order:
        words = [w for s, u in words for w in ((s, u+(a,)), (-s, (a,)+u))]
    return tuple([(s, ("y",)+u) for s, u in words]+[(-s, u+("y",)) for s, u in words])


def d(n, word, relative=False, only=None):
    """d_n on a word given as a tuple of traces, or only its part that acts on one set of positions.

    Returns {traces: {power of N: coefficient}}.
    """
    out = {}
    places = [(i, j) for i, t in enumerate(word) for j in range(len(t))]
    flat = [x for t in word for x in t]
    for subset in [only] if only else combinations(range(len(flat)), n+1):
        active = [flat[p] for p in subset]
        ghosts = [p for p in subset if flat[p][0] == C]
        if len(ghosts) > 1:
            continue
        # The operation is odd. An active ghost is first moved to the front.
        sign0 = -1 if ghosts and sum(x[0] for x in flat[:ghosts[0]]) % 2 else 1
        for order in permutations(range(n+1)):
            jets = [active[o] for o in order]
            for choice in product(*(tuple(split(x[1])) for x in jets)):
                weight, left, right = Q(1), (0, 0), (0, 0)
                for (i, c), x in zip(choice, jets):
                    weight *= c
                    left, right = add(left, i), add(right, sub(x[1], i))
                weight *= fan_moment(tuple(sum(i) for i, _ in choice),
                                     tuple(sum(x[1])-sum(i) for (i, _), x in zip(choice, jets)))
                weight *= -sign0*(Q(1, 2) if ghosts else 1)
                for m in range(n+1):
                    x = (C, add(left, (n-m, m)))
                    y = (C if ghosts else B, add(right, (m, n-m)))
                    if relative and (x == (C, (0, 0)) or y == (C, (0, 0))):
                        continue
                    insert(out, word, places, subset, order, x, y, weight*comb(n, m)*(-1)**m)
    return out


def insert(out, word, places, subset, order, x, y, weight):
    """Put t_a at the path positions 1..n and the nested commutator at the last one."""
    n = len(order)-1
    last = subset[order[-1]]
    slots = {places[subset[order[i]]]: ((T, i),) for i in range(n)}
    target = places[last]
    before = 0                               # ghosts that stay, to the left of the target
    for p, (i, j) in enumerate(places):
        if p < last and p not in subset and word[i][j][0] == C:
            before += 1
    for s, u in nested(tuple(range(n))):
        letters = tuple(x if a == "x" else y if a == "y" else (T, a) for a in u)
        swap = -1 if y[0] == C and u.index("y") < u.index("x") else 1
        # x y stand at the far left; move both to the target
        move = -1 if before*(1+y[0]) % 2 else 1
        traces = []
        for i, t in enumerate(word):
            new = ()
            for j, z in enumerate(t):
                new += letters if (i, j) == target else slots.get((i, j), (z,))
            traces.append(new)
        for c, power, ts in contract(tuple(traces)):
            put(out, ts, power, weight*s*swap*move*c)


def apply(n, poly, relative=False):
    out = {}
    for word, coefficient in poly.items():
        for w, c in d(n, word, relative).items():
            for p, u in coefficient.items():
                for q, v in c.items():
                    slot = out.setdefault(w, {})
                    slot[p+q] = slot.get(p+q, 0)+u*v
    return clean(out)


def clean(poly):
    out = {}
    for w, c in poly.items():
        c = {p: v for p, v in c.items() if v}
        if c:
            out[w] = c
    return out


def total(*polys):
    out = {}
    for poly in polys:
        for w, c in poly.items():
            slot = out.setdefault(w, {})
            for p, v in c.items():
                slot[p] = slot.get(p, 0)+v
    return clean(out)


def poly(*traces):
    got = normal(traces)
    return {} if got is None else {got[0]: {0: Q(got[1])}}
