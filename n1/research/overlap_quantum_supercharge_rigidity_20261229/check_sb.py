"""The commutator of S and B at first and second order, and the operators that a measured source could mix in. Exact.

    python3 -I -B check_sb.py

This is the source of a review of the comparison branch of #305 (commit b5d7efe38): its operators L, K, C, R and P2, recomputed with
the products and charges of #1437 and with the center formula of check_center.py. In units h, with t = -h, the statement is
[S, B] = (2/3) t K - t^2 R/18. The last part counts words in the free letters of the physical theory by characters.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement

from sys import path
from pathlib import Path
path.insert(0, str(Path(__file__).resolve().parent))
from check_center import center, commutator  # noqa: E402
from fans import fan  # noqa: E402
from marked import marked  # noqa: E402
from marked_two import marked_two  # noqa: E402
from pure_bf import B, C, E1, E2, Jet, Z, accumulate, combine, f, trace, tree  # noqa: E402


def bilinear(one, two, terms):
    return combine(*((c, trace(one, two, a, b)) for c, a, b in terms))


def same(p, q, factor):
    return bool(q) and not combine((1, p), (-factor, q))


def ok(value, what):
    if not value:
        raise SystemExit("FAIL "+what)
    print("PASS", what, flush=True)


def commutators():
    s, b = trace(C, C, E1, E2), trace(B, B)
    c = bilinear(B, C, [(-1, E1, E2), (1, E2, E1)])
    l = bilinear(B, C, [(1, (2, 0), (0, 2)), (-2, (1, 1), (1, 1)), (1, (0, 2), (2, 0))])
    r = bilinear(C, C, [(1, (3, 0), (0, 3)), (-3, (2, 1), (1, 2))])
    k = combine((Q(-1, 2), tree(l)))
    p2 = {}
    for i, j, sign in ((E1, E2, 1), (E2, E1, -1)):
        for x in range(3):
            for y in range(3):
                for z in range(3):
                    accumulate(p2, (Jet(B, x, i), Jet(B, y, Z), Jet(C, z, j)), sign*f(x, y, z))
    # the charge is d_0 + h d_1, so its coefficient of t is -d_1; the note uses J from 1 to 0, which is -center
    ok(same(fan(1, l), r, Q(1, 3)) and same(fan(1, b), c, 2) and not fan(1, s) and not tree(s) and not tree(b),
       "the charges: d L = -2K, q_1 L = -R/3, q_1 B = -2C, q_1 S = 0 in units of t")
    ok(same(center(s, b), l, Q(1, 3)) and same(center(s, c), r, Q(-1, 12)), "the center formula: J(S,B) = -L/3 and J(S,C) = R/12 from 1 to 0")
    ok(same(commutator(marked, s, b), k, Q(-2, 3)), "[S,B] at first order from P_1: (2/3) t K")
    ok(same(commutator(marked_two, s, b), r, Q(-1, 18)), "[S,B] at second order from P_2: -t^2 R/18 = t^2 (R/9 - R/6)")
    dl, dp = tree(l), tree(p2)
    word = next(iter(dl), None)
    ok(p2 and dp and dl and combine((dl[word], dp), (-dp.get(word, 0), dl)), "P2 and its tree charge are not zero, and d P2 is not a multiple of d L")


def mode(kind, d):
    """Weights (left, right, colour) of a free letter with d derivatives modulo the equations of motion, all doubled."""
    left, right = {"l": (d+1, d), "m": (d, d+1), "F": (d+2, d), "G": (d, d+2)}[kind]
    return [(x, y, z) for x in range(-left, left+1, 2) for y in range(-right, right+1, 2) for z in (-2, 0, 2)]


def power(kind, d, n):
    out = {0: Counter({(0, 0, 0): 1})}
    out.update({k: Counter() for k in range(1, n+1)})
    for w in mode(kind, d):
        for k in range(n, 0, -1) if kind in "lm" else range(1, n+1):       # l, m are fermions
            for v, c in list(out[k-1].items()):
                out[k][tuple(a+b for a, b in zip(v, w))] += c
    return out[n]


def times(a, b):
    out = Counter()
    for v, c in a.items():
        for w, d in b.items():
            out[tuple(x+y for x, y in zip(v, w))] += c*d
    return out


def words():
    """Singlets of left spin 0 with charge 1 mod 4 and doubled right weight 5 or 7, by twice the dimension, up to 13/2."""
    base, charge = {"l": 3, "m": 3, "F": 4, "G": 4}, {"l": 1, "m": -1, "F": 0, "G": 0}
    letters = [(kind, d) for kind in base for d in range(6) if base[kind]+2*d <= 13]
    found = {5: Counter(), 7: Counter()}
    for n in range(1, 5):
        for word in combinations_with_replacement(letters, n):
            weight = sum(base[k]+2*d for k, d in word)
            if weight > 13 or sum(charge[k] for k, d in word) % 4 != 1:
                continue
            total = Counter({(0, 0, 0): 1})
            for (kind, d), m in Counter(word).items():
                total = times(total, power(kind, d, m))
            for right in found:
                value = total[0, right, 0]-total[2, right, 0]-total[0, right, 2]+total[2, right, 2]
                if value:
                    found[right][weight, "".join(k for k, d in word)] += value
    return {k: dict(v) for k, v in found.items()}


def main():
    commutators()
    found = words()
    ok(found[7] == {} and sorted(found[5].values()) == [1, 1] and {w for w, _ in found[5]} == {13},
       f"left spin 0, right weight 5/2, charge 1 mod 4: none below dimension 13/2 and two there, both of right spin 5/2: {found[5]}")


if __name__ == "__main__":
    main()
