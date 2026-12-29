"""Equivariant connected maps X_n: Sym^{n+1}(jets) -> Sym^2(jets) on explicit SU(2) or SU(3) jets.

An SL2-equivariant map that lowers the number of b's by n and raises the ghost number by one splits
the derivatives of each input binomially between the two outputs and applies the wedge n times
(rigidity.md, Lemma 1).  The free data are numbers W[kind, colour tensor, (a_i), (b_i)] that depend
only on how many derivatives of input i go to the first and to the second output.
The equations  d_0 X + X d_0 = source  are read off word by word, modulo a prime.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import comb

from pure_bf import B, C, Jet, accumulate, add, f, split, sub

P = 2**61 - 1


def pairings(ix):
    if not ix:
        yield ()
        return
    for k in range(1, len(ix)):
        for rest in pairings(ix[1:k] + ix[k+1:]):
            yield ((ix[0], ix[k]),) + rest


class SU2:
    """Orthonormal basis with structure constants f. Invariants: metrics times at most one f."""
    dim = 3
    bracket = {a: [(x, y, f(a, x, y)) for x, y in product(range(3), repeat=2) if f(a, x, y)] for a in range(3)}

    @staticmethod
    @cache
    def tensors(m):
        ix = tuple(range(m))
        if m % 2 == 0:
            return [((), p) for p in pairings(ix)]
        return [(t, p) for t in combinations(ix, 3) for p in pairings(tuple(i for i in ix if i not in t))]

    @staticmethod
    @cache
    def invariants(inputs):
        """Nonzero entries (tensor, D, E, value) for fixed input colours."""
        out = []
        for k, (t, pairs) in enumerate(SU2.tensors(len(inputs)+2)):
            for d, e in product(range(3), repeat=2):
                c = inputs + (d, e)
                if all(c[i] == c[j] for i, j in pairs):
                    v = f(*(c[i] for i in t)) if t else 1
                    if v:
                        out.append((k, d, e, v))
        return out


def matmul(x, y):
    return tuple(sum(x[3*i+k]*y[3*k+j] for k in range(3)) for i in range(3) for j in range(3))


def trace3(x):
    return x[0]+x[4]+x[8]


class SU3:
    """Real matrices orthogonal for the trace form, norms in eta. Invariants: products of traces."""
    dim = 8
    basis = tuple(tuple(m) for i, j in ((0, 1), (0, 2), (1, 2)) for sign in (1, -1)
                  for m in [[1 if (a, b) == (i, j) else sign if (a, b) == (j, i) else 0
                             for a in range(3) for b in range(3)]]) + (
        (1, 0, 0, 0, -1, 0, 0, 0, 0), (1, 0, 0, 0, 1, 0, 0, 0, -2))
    eta = tuple(sum(t[3*i+k]*t[3*k+i] for i in range(3) for k in range(3)) for t in basis)
    bracket = {}

    @staticmethod
    @cache
    def cycles(m):
        out = []
        for p in permutations(range(m)):
            if any(p[i] == i for i in range(m)):
                continue
            seen, parts = set(), []
            for i in range(m):
                if i not in seen:
                    c = [i]
                    while p[c[-1]] != i:
                        c.append(p[c[-1]])
                    seen.update(c)
                    parts.append(tuple(c))
            out.append(tuple(parts))
        return out

    @staticmethod
    @cache
    def trace(colours):
        x = SU3.basis[colours[0]]
        for c in colours[1:]:
            x = matmul(x, SU3.basis[c])
        return trace3(x)

    @staticmethod
    @cache
    def invariants(inputs):
        norm = 1
        for a in inputs:
            norm = norm*pow(SU3.eta[a], -1, P) % P      # input letters carry upper indices
        out = []
        for d, e in product(range(8), repeat=2):
            c = inputs + (d, e)
            for k, parts in enumerate(SU3.cycles(len(c))):
                v = norm
                for part in parts:
                    v = v*SU3.trace(tuple(c[i] for i in part))
                    if not v:
                        break
                if v:
                    out.append((k, d, e, v % P))
        return out


for _a in range(8):
    SU3.bracket[_a] = []
    for _x, _y in product(range(8), repeat=2):
        _v = SU3.trace((_x, _y, _a)) - SU3.trace((_y, _x, _a))
        if _v:
            assert _v % SU3.eta[_a] == 0
            SU3.bracket[_a].append((_x, _y, _v//SU3.eta[_a]))


@cache
def d0(algebra, letter):
    """The tree differential of one letter, undifferentiated ghosts included."""
    out = {}
    for i, c in split(letter.index):
        for x, y, v in algebra.bracket[letter.color]:
            accumulate(out, (Jet(C, x, i), Jet(letter.parity, y, sub(letter.index, i))), c*v)
    half = pow(2, -1, P)
    return {w: v*half % P if letter.parity else v % P for w, v in out.items()}


def merge(out, word, vec, scale):
    """Add scale*vec to the canonical form of a word; vec is a dict unknown -> number."""
    one = {}
    accumulate(one, word, 1)
    for w, s in one.items():
        row = out.setdefault(w, {})
        for u, c in vec.items():
            v = (row.get(u, 0) + c*scale*s) % P
            if v:
                row[u] = v
            else:
                row.pop(u, None)


@cache
def kernel(algebra, active):
    """X on n+1 letters as {two output letters: {unknown: number}}. At most one ghost."""
    n = len(active)-1
    ghosts = [x for x in active if x.parity]
    evens = [x for x in active if not x.parity]
    kind = len(ghosts)
    out = {}
    if kind > 1:
        return out
    for order in permutations(evens):
        letters = tuple(ghosts) + order
        cols = algebra.invariants(tuple(x.color for x in letters))
        for choice in product(*(tuple(split(x.index)) for x in letters)):
            weight, left = 1, (0, 0)
            total = (0, 0)
            for (i, c), x in zip(choice, letters):
                weight *= c
                left = add(left, i)
                total = add(total, x.index)
            a = tuple(sum(i) for i, _ in choice)
            b = tuple(sum(x.index)-s for x, s in zip(letters, a))
            for tau, d, e, v in cols:
                vec = {(kind, tau, a, b): 1}
                for k in range(n+1):
                    merge(out, (Jet(C, d, add(left, (n-k, k))),
                                Jet(C if kind else B, e, add(sub(total, left), (k, n-k)))),
                          vec, weight*v*comb(n, k)*(-1)**k)
    return {w: r for w, r in out.items() if r}


def apply(algebra, n, word):
    out = {}
    for subset in combinations(range(len(word)), n+1):
        active = tuple(word[i] for i in subset)
        if sum(x.parity for x in active) > 1:
            continue
        sign = sum(sum(x.parity for x in word[:i]) for i in subset if word[i].parity)
        rest = tuple(x for i, x in enumerate(word) if i not in subset)
        for pair, vec in kernel(algebra, active).items():
            merge(out, pair+rest, vec, (-1)**sign)
    return out


def commutator(algebra, n, word):
    """(d_0 X + X d_0) on a word, absolute alphabet."""
    out = {}
    for w, vec in apply(algebra, n, word).items():
        s = 1
        for i, x in enumerate(w):
            for v, c in d0(algebra, x).items():
                merge(out, w[:i]+v+w[i+1:], vec, s*c)
            s = -s if x.parity else s
    s = 1
    for i, x in enumerate(word):
        for v, c in d0(algebra, x).items():
            for w, vec in apply(algebra, n, word[:i]+v+word[i+1:]).items():
                merge(out, w, vec, s*c)
        s = -s if x.parity else s
    return {w: r for w, r in out.items() if r}


def mod(c):
    return c.numerator*pow(c.denominator, -1, P) % P if hasattr(c, "denominator") else c % P


def words(algebra, n, order):
    """All words b^{n+1}, c b^n and b^n (the last tests both outputs of d_0 b) of one total order."""
    def jets(k, total):
        if not k:
            if not total:
                yield ()
            return
        for t in range(total+1):
            for i in range(t+1):
                for rest in jets(k-1, total-t):
                    yield ((t-i, i),) + rest
    for ghosts, k in ((0, n+1), (1, n+1), (0, n)):
        for ix in jets(k, order):
            for cols in product(range(algebra.dim), repeat=k):
                w = tuple(Jet(C if ghosts and j == 0 else B, c, i) for j, (c, i) in enumerate(zip(cols, ix)))
                if list(w[ghosts:]) == sorted(w[ghosts:]):
                    yield w


class Echelon:
    """Reduced rows over F_P. The key None is the inhomogeneous column and is never a pivot."""

    def __init__(self):
        self.rows, self.bad = {}, False

    def reduce(self, row):
        row = dict(row)
        for p in [u for u in row if u in self.rows]:
            c = row.get(p, 0)
            if c:
                for u, v in self.rows[p].items():
                    t = (row.get(u, 0) - c*v) % P
                    if t:
                        row[u] = t
                    else:
                        row.pop(u, None)
        return row

    def add(self, row):
        row = self.reduce(row)
        pivots = [u for u in row if u is not None]
        if not pivots:
            self.bad |= bool(row)
            return False
        p = min(pivots)
        inv = pow(row[p], -1, P)
        row = {u: v*inv % P for u, v in row.items()}
        for q, old in self.rows.items():
            c = old.get(p, 0)
            if c:
                for u, v in row.items():
                    t = (old.get(u, 0) - c*v) % P
                    if t:
                        old[u] = t
                    else:
                        old.pop(u, None)
        self.rows[p] = row
        return True


def solve(algebra, n, top, source=None):
    """Echelon form of all equations on inputs of total derivative order at most top."""
    e = Echelon()
    for order in range(top+1):
        for word in words(algebra, n, order):
            lhs = commutator(algebra, n, word)
            rhs = source(word) if source else {}
            for w in lhs.keys() | rhs.keys():
                row = dict(lhs.get(w, {}))
                if w in rhs:
                    row[None] = mod(rhs[w])
                e.add(row)
    return e


def freedom(algebra, n, top, e):
    """Dimension of the space of restrictions to inputs of order at most top of the solutions of e.

    Reducing the coefficients of X modulo the equations leaves linear forms on the solution space,
    and their rank is the dimension of the space of operators."""
    seen = Echelon()
    for order in range(top+1):
        for word in words(algebra, n, order):
            if len(word) == n+1:
                for vec in kernel(algebra, word).values():
                    row = e.reduce(vec)
                    row.pop(None, None)
                    seen.add(row)
    return len(seen.rows)


def value(vec, e):
    """The forced value of a coefficient, or None when the equations leave it open."""
    row = e.reduce(vec)
    # A solved row reads u + ... = row[None], so reduction leaves minus the value.
    rest = row.pop(None, 0)
    return None if row else -rest % P
