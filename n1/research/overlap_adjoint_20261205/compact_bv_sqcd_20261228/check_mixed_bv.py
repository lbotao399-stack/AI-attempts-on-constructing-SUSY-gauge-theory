"""Graded list tests for mixed_bv.md, including a finite contact change."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

o = run_path(str(Path(__file__).with_name("overlap.py")))
g, C = o["GAMMA"], o["C"]


# Ordered input slots, (identity, odd, momentum). Keep the slot order,
# suppress integrated units and contract only momentum-zero pairs.
@cache
def change(word, strength):
    if not word:
        return {(): 1}
    head, tail = word[0], word[1:]
    out = Counter({(head,)+r: c for r, c in change(tail, strength).items()})
    if not head[1]:
        for j, other in enumerate(tail):
            if not other[1] and head[2]+other[2] == 0:
                for r, c in change(tail[:j]+tail[j+1:], strength).items():
                    out[r] += strength*c
    return dict(out)


@cache
def unary(word, barred):
    # q chi = F, qbar F = p chi, {q, qbar} = p.
    out = Counter()
    sign = 1
    for i, (num, odd, p) in enumerate(word):
        if odd != barred:
            image = word[:i]+((num, not odd, p),)+word[i+1:]
            out[image] += sign*(p if barred else 1)
        if odd:
            sign *= -1
    return dict(out)


@cache
def explicit(word, barred, strength):
    out = Counter(unary(word, barred))
    if not barred:
        sign = 1
        for i, (_, odd, p) in enumerate(word):
            if odd:
                for j, (_, odd2, p2) in enumerate(word):
                    if not odd2 and p+p2 == 0:
                        out[tuple(v for k, v in enumerate(word) if k not in (i, j))] -= sign*strength
                sign *= -1
    return dict(out)


def apply(state, op, *args):
    out = Counter()
    for w, a in state.items():
        for v, b in op(w, *args).items():
            out[v] += a*b
    return {w: a for w, a in out.items() if a}


def r(w, barred, strength):
    state = change(w, strength)
    return apply(apply(state, unary, barred), change, -strength)


class TestWard(TestCase):
    def test_conjugation_and_brackets(self):
        cases = 0
        for n in range(1, 7):
            for parity in product((False, True), repeat=n):
                for ps in [(-1, 1, -1, 1, -1, 1), (-1, 0, 1, 2, -2, 0),
                           (1, 1, 0, -1, -1, 4)]:
                    w = tuple((i, v, ps[i]) for i, v in enumerate(parity))
                    strength = 3
                    self.assertEqual(apply(change(w, strength), change, -strength), {w: 1})
                    for b in (False, True):
                        image = r(w, b, strength)
                        self.assertEqual(image, apply({w: 1}, explicit, b, strength))
                        self.assertFalse(apply(image, explicit, b, strength))
                    pair = Counter(apply(r(w, True, strength), explicit, False, strength))
                    pair.update(apply(r(w, False, strength), explicit, True, strength))
                    self.assertEqual(pair, Counter({w: sum(ps[:n])}))
                    cases += 1
        print(cases, "finite list conjugations including both chiralities")

    def test_ghost_residual(self):
        # Without the binary correction the contact changes the mixed
        # bracket if it is kept on only one of the two placements.
        w = ((0, True, 1), (1, False, -1))
        self.assertEqual(r(w, False, 3)[()], -3)
        reverse = tuple(reversed(w))
        self.assertEqual(r(reverse, False, 3)[()], -3)
        w = ((2, True, 5),)+w
        self.assertEqual(r(w, False, 3)[(w[0],)], 3)
        two = ((1, False, -2), (2, False, 2))
        with_both = apply(r(two, True, 3), explicit, False, 3)
        self.assertNotIn((), with_both)
        term = list(r(two, True, 3).items())[0]
        self.assertEqual(abs(apply(dict([term]), explicit, False, 3)[()]), 6)

    def test_spin_delta(self):
        rng = np.random.default_rng(1262)
        for p in rng.integers(-12, 13, (100, 4)):
            slash = sum(a*b for a, b in zip(g, p, strict=True))
            prop = 1j*slash@np.linalg.inv(C)/(p@p)
            np.testing.assert_allclose(1j*C@slash@prop, -np.eye(4), atol=1e-14)
        # Recover the constant from nonzero momenta, after a random
        # quadratic point contact. Translation differentiation raises
        # its degree by exactly one or annihilates the coefficient.
        for v in [(1, 0, 0, 0), (0, 0, 0, 1), (1, -1, 2, 1)]:
            slash = sum(a*b for a, b in zip(g, v, strict=True))
            prop = 1j*slash@np.linalg.inv(C)/sum(j*j for j in v)
            B = rng.normal(size=(3, 4, 4))
            def sample(r):
                K = prop/r+B[0]+r*B[1]+r*r*B[2]
                return 1j*r*C@slash@K
            value = (4*(sample(1)+sample(-1))-sample(2)-sample(-2))/6
            np.testing.assert_allclose(value, -np.eye(4), atol=2e-14)


if __name__ == "__main__":
    main()
