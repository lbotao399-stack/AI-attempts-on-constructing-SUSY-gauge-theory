"""Coefficient of h in the ordered marked product for pure holomorphic BF.

Use the triangle with one input in each marked slot. The extra dotted
derivative acts on the remaining letters of the FIRST slot.
"""

from collections import defaultdict
from functools import cache

from pure_bf import B, C, E1, E2, Jet, accumulate, add, combine, derivative, f, moment, split, sub


@cache
def marked_weights(alpha, beta):
    """Taylor coefficients for positions r z + (1-r) w and t(w-z)."""
    weights = defaultdict(int)
    for i, x in split(alpha):
        for j, y in split(beta):
            m = sum(sub(alpha, i))
            a = m + sum(sub(beta, j))
            weights[add(i, j)] += (-1)**m*x*y*moment(sum(j), sum(i), a, 0)
    return {k: q for k, q in weights.items() if q}


@cache
def differentiated(word, index):
    return derivative({word: 1}, index)


def marked_words(u, v):
    """Order-one marked product. Operands are canonical monomials."""
    out = {}
    if len(u) < 2:
        return out
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            if a.color == b.color or a.parity+b.parity > 1:
                continue
            color = 3-a.color-b.color
            total = add(a.index, b.index)
            # Left Grassmann derivatives. For a c from slot two, the
            # common theta also crosses the full first input.
            moves = (a.parity*sum(x.parity for x in u[:i])
                     + b.parity*(sum(x.parity for x in u)+sum(x.parity for x in v[:j])))
            weight = -f(color, a.color, b.color)*(-1)**moves
            left, right = u[:i]+u[i+1:], v[:j]+v[j+1:]
            kind = C if a.parity or b.parity else B
            for k, c in marked_weights(a.index, b.index).items():
                for x, y, sign in ((E1, E2, 1), (E2, E1, -1)):
                    letter = Jet(kind, color, add(k, x))
                    for w, d in differentiated(left, add(sub(total, k), y)).items():
                        accumulate(out, (letter,)+w+right, weight*c*sign*d)
    return out


def marked(p, q):
    return combine(*((c*d, marked_words(u, v)) for u, c in p.items() for v, d in q.items()))
