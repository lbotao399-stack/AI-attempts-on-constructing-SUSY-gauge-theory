"""Reproduce the pure SU(2) BF checks using only the Python standard library."""

import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fans import allocation, chain, fan, fan_moment
from marked import marked
from marked_two import marked_two, piece
from pure_bf import (B, C, COLORS, E1, E2, Z, Jet, accumulate, add, axis, by_translation,
                     color_entries, combine, derivative, f, loop, one_pair, quadratic_tower,
                     split, sub, times, trace, tree, triangle)


COUNTS = Counter()
O, J1, J2, G = quadratic_tower()


def check(test, group, *case):
    if not test:
        raise AssertionError((group, *case))
    COUNTS[group] += 1


def up_to(bound):
    for n in range(bound+1):
        for i in range(n+1):
            yield i, n-i


def parity(p):
    return sum(x.parity for x in next(iter(p))) % 2


def rank(columns):
    """Exact sparse echelon reduction in the free jet algebra."""
    basis = {}
    for col in columns:
        v = dict(col)
        while v:
            r = min(v)
            if r not in basis:
                basis[r] = {k: Q(c, v[r]) for k, c in v.items()}
                break
            v = combine((1, v), (-v[r], basis[r]))
    return len(basis)


def epsilon(types):
    out = {}
    for colors in permutations(COLORS):
        w = tuple(Jet(p, i, a) for (p, a), i in zip(types, colors, strict=True))
        accumulate(out, w, f(*colors))
    return out


def pairtrace(s, t):
    return trace(s[0], t[0], s[1], t[1])


def check_kernel():
    for a, b in product(COLORS, repeat=2):
        matrix = {(i, j): v for i, j, v in color_entries(a, b)}
        for i, j in product(COLORS, repeat=2):
            delta = int(a == b and i == j)-int(a == j and i == b)
            check(matrix.get((i, j), 0) == delta, 'color', a, b, i, j)
        check({(i, j): -v for i, j, v in chain((a, b))} == matrix, 'color', a, b)
    for n in range(1, 11):
        zero = (0,)*(n+1)
        check(fan_moment(zero, zero) == Q(1, factorial(n)**3 * (n+1)), 'fan volumes', n)
    for a in up_to(10):
        for b in up_to(10-sum(a)):
            w = triangle(a, b)
            check(by_translation(a, b) == w, 'shifted triangle', a, b)
            check(all(v > 0 for v in w.values()), 'shifted triangle', a, b)
            check(set(w) == {k for k, _ in split(add(a, b))}, 'triangle support', a, b)
            check(w == {sub(add(a, b), k): v for k, v in triangle(b, a).items()},
                  'shifted triangle', a, b)
            if sum(add(a, b)) <= 6:
                check(w == allocation((a, b)), 'shifted triangle', a, b)
    # Explicit absolute words include c_0 here. The relative projection
    # before applying the next differential is valid only on invariants.
    for p, q in product((B, C), repeat=2):
        for a in up_to(3):
            for b in up_to(3-sum(a)):
                for i, j in ((0, 0), (0, 1), (1, 0)):
                    x, y = Jet(p, i, a), Jet(q, j, b)
                    u = {}
                    accumulate(u, (x, y))
                    check(one_pair(x, y) == one_pair(y, x), 'pair symmetry', x, y)
                    check(fan(1, u) == loop(u) == one_pair(x, y), 'two-letter fan', x, y)
                    check(not loop(loop(u)), 'pair square', x, y)
                    check(fan(0, u, False) == tree(u, False), 'absolute tree', x, y)
                    check(not combine((1, loop(tree(u, False))), (1, tree(loop(u), False))),
                          'absolute anticommutator', x, y)
                    for step in (E1, E2):
                        check(axis(loop(u), step) == loop(axis(u, step)), 'pair translation', x, y)


def check_quadratic():
    check(loop(O) == combine((2, axis(J1, E2)), (-2, axis(J2, E1))),
          'tower', 'curl')
    check(loop(J1) == axis(G, E1) and loop(J2) == axis(G, E2), 'tower', 'gradient')
    check(not loop(G) and G, 'tower', 'gaugino')
    for total in up_to(8):
        i, j = total
        for r, s in ((B, B), (B, C), (C, C)):
            columns = []
            for a, _ in split(total):
                b = sub(total, a)
                if (r == s and a > b) or (r == C and a == b):
                    continue
                if (r == C and a == Z) or (s == C and b == Z):
                    continue
                columns.append(trace(r, s, a, b))
            if r == s == B:
                predicted = [derivative(O, total)]
            elif r == s == C:
                predicted = [derivative(G, (i-1, j-1))] if i*j else []
            else:
                predicted = [derivative(p, sub(total, e)) for p, e, count in
                             ((J1, E1, i), (J2, E2, j)) if count]
            key = (r, s, total)
            check(rank(columns) == len(columns), 'rank', key)
            check(rank([tree(p) for p in columns])+len(predicted) == len(columns), 'rank', key)
            check(rank(predicted) == len(predicted) and all(not tree(p) for p in predicted),
                  'rank', key)
            check(rank(columns+predicted) == len(columns), 'rank', key)
        for t in (O, J1, J2, G):
            v = derivative(t, total)
            check(not tree(v) and not tree(v, False), 'closed tower', total)
            check(loop(v) == derivative(loop(t), total), 'tower translation', total)


def invariants(letters):
    n = len(letters)
    if n == 2:
        yield pairtrace(*letters)
    if n == 3:
        yield epsilon(letters)
    if n == 4:
        for i in range(1, n):
            rest = [letters[j] for j in range(1, n) if j != i]
            yield times(pairtrace(letters[0], letters[i]), pairtrace(*rest))
    if n == 5:
        for i in range(n):
            for j in range(i+1, n):
                rest = [letters[k] for k in range(n) if k not in (i, j)]
                yield times(pairtrace(letters[i], letters[j]), epsilon(rest))


def multiplicity(letters):
    """Trivial SU(2) multiplicity in the symmetric/exterior tensor product."""
    char = Counter({0: 1})
    for (odd, _), k in Counter(letters).items():
        weights = [sum(x) for x in combinations_with_replacement((-1, 0, 1), k)
                   if not odd or len(set(x)) == k]
        new = Counter()
        for m, c in char.items():
            for w in weights:
                new[m+w] += c
        char = new
    return char[0]-char[1]


def check_differential(p, case):
    b_count = max(sum(1-x.parity for x in u) for u in p)
    images = [fan(n, p) for n in range(b_count+1)]
    check(images[0] == tree(p) == tree(p, False), 'relative domain', case)
    check((images[1] if b_count else {}) == loop(p), 'full one-loop', case)
    for n in range(b_count+1):
        # Terms outside this range vanish by b-count, including on the intermediate word.
        square = combine(*((1, fan(n-i, images[i])) for i in range(n+1)))
        check(not square, 'nilpotence', case, n)
        check(tree(images[n]) == tree(images[n], False), 'relative image', case, n)
        check(all(not x.parity or x.index != Z for w in images[n] for x in w),
              'no constant ghost', case, n)


def check_sector(bound=5):
    alphabet = [(kind, a) for kind in (B, C) for a in up_to(bound-1+kind)
                if kind == B or a != Z]
    dimension = Counter()
    check_differential({(): 1}, ())
    for size in range(1, bound+1):
        possible = [x for x in alphabet if sum(x[1])+1-x[0] <= bound-size+1]
        for letters in combinations_with_replacement(possible, size):
            cost = sum(1-p+sum(a) for p, a in letters)
            if cost > bound:
                continue
            basis = []
            for poly in invariants(letters):
                if poly and rank(basis+[poly]) > len(basis):
                    basis.append(poly)
                    check_differential(poly, letters)
            check(len(basis) == multiplicity(letters), 'SU(2) multiplicity', letters)
            dimension[cost] += len(basis)
    dims = [1]+[dimension[k] for k in range(1, bound+1)]
    check(dims == [1, 0, 4, 22, 66, 208], 'full dimensions')
    print('invariant dimensions at weights 0 to 5', dims)
    for t in (O, J1, G):
        check_differential(times(O, times(O, t)), 'six letters')
    fourth = times(O, O)
    residual = loop(loop(fourth))
    witness = (Jet(B, 0, Z), Jet(B, 0, E2), Jet(C, 1, E1), Jet(C, 1, (1, 1)))
    check(len(residual) == 72 and not tree(fourth) and residual.get(witness) == Q(10, 3),
          'quartic control')
    check(residual == combine((-1, tree(fan(2, fourth)))), 'quartic control')


def check_leibniz(p, q):
    sign = (-1)**parity(p)
    classical = times(p, q)
    first, second = marked(p, q), marked_two(p, q)
    check(not tree(p) and not tree(q) and not tree(classical), 'product tree')
    left = [classical, first, second]
    for order, operator in enumerate((times, marked, marked_two), start=1):
        lhs = combine(*((1, fan(order-i, z)) for i, z in enumerate(left) if i <= order))
        rhs = combine((1, operator(loop(p), q)), (sign, operator(p, loop(q))))
        check(lhs == rhs, 'product Leibniz', order, p, q)
    # Coefficients at order >= 4 vanish directly by arity.
    for step in (E1, E2):
        for op, z in ((marked, first), (marked_two, second)):
            check(axis(z, step) == combine((1, op(axis(p, step), q)), (1, op(p, axis(q, step)))),
                  'product translation', step, p, q)


def check_products():
    omega = epsilon(((B, Z), (B, E1), (B, E2)))
    hessian = combine((1, trace(B, B, (1, 1), (1, 1))), (-1, trace(B, B, (2, 0), (0, 2))))
    check(marked(O, O) == combine((-4, omega)) and omega, 'marked quartic')
    check(piece(False, O, O) == combine((Q(1, 3), hessian)), 'marked quartic')
    check(piece(True, O, O) == combine((Q(2, 3), hessian)), 'marked quartic')
    check(marked_two(O, O) == hessian and hessian, 'marked quartic')
    for p, q in product((O, J1, J2, G), repeat=2):
        for a in up_to(2):
            for b in up_to(2-sum(a)):
                check_leibniz(derivative(p, a), derivative(q, b))
    # Also exercise nonclosed, noninvariant inputs in the absolute complex.
    for i, j in ((0, 1), (1, 2)):
        for t, u in product(((B, Z), (B, (1, 1)), (C, E1)), repeat=2):
            p = {(Jet(t[0], i, t[1]),): 1}
            q = {(Jet(u[0], j, u[1]),): 1}
            for r in (p, times(p, J2)):
                sign = (-1)**parity(r)
                lhs = combine((1, tree(marked(r, q), False)), (1, loop(times(r, q))))
                rhs = combine((1, marked(tree(r, False), q)), (sign, marked(r, tree(q, False))),
                              (1, times(loop(r), q)), (sign, times(r, loop(q))))
                check(lhs == rhs, 'absolute Leibniz', r, q)



def check_curvature_jets():
    letters = tuple(up_to(5))

    def restrict(p):
        return {w: c for w, c in p.items() if all(x.color == 0 for x in w)}

    def generate(start, space, chosen):
        for i in range(start, len(letters)):
            price = 2+sum(letters[i])
            if price > space:
                break
            word = chosen+(letters[i],)
            yield word
            yield from generate(i, space-price, word)

    u = {a: derivative(O, a) for a in letters}
    curls = {a: restrict(derivative(loop(O), a)) for a in letters}
    pure, images = [], []
    for factors in generate(0, 7, ()):
        actual, expected = {(): 1}, {}
        for a in factors:
            v = u[a]
            expected = combine((1, times(expected, restrict(v))),
                               (1, times(restrict(actual), curls[a])))
            actual = times(actual, v)
        image = restrict(loop(actual))
        check(not tree(actual) and image == expected and image, 'Cartan on all jets', factors)
        pure.append(restrict(actual))
        images.append(image)
    check(rank(pure) == rank(images) == len(pure), 'independent Cartan images')
    # Nonzero isotropic starting value and arbitrary formal positive jets.
    # Use jets with first coordinate real, second purely imaginary, third zero.
    t = {Z: (1, 1)}
    for i, a in enumerate(letters[1:]):
        rest = sum(c*(t[b][0]*t[sub(a, b)][0]-t[b][1]*t[sub(a, b)][1])
                   for b, c in split(a) if b not in (Z, a))
        t[a] = (Q((i+1)**2-rest, 2), 0)
        # The second formal coordinate is i times the second entry.
        check(sum(c*(t[b][0]*t[sub(a, b)][0]-t[b][1]*t[sub(a, b)][1])
                  for b, c in split(a)) == (i+1)**2, 'isotropic slice', a)


if __name__ == "__main__":
    for group in (check_kernel, check_quadratic, check_sector, check_curvature_jets, check_products):
        group()
        print(group.__name__, 'OK', flush=True)
    print(dict(COUNTS))
    print('PASS', sum(COUNTS.values()), 'exact checks')
