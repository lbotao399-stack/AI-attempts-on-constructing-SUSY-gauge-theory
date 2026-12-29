#!/usr/bin/env python3
"""Finite checks for overlap_equations_every_weight_dec29.md.

(5) for rows of either parity and the slot expansion (2), exactly, in exterior
algebras; the exponents of (7) in a scalar model of the recursion.  The
analytic estimates are inputs and are not tested.
"""
import hashlib
import importlib.util
import itertools
import pathlib
import random
import re
import sys
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
NOTE = HERE / "overlap_equations_every_weight_dec29.md"
LOCAL = HERE / "check_overlap_local_breaking_expansion_dec29.py"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("local_expansion", LOCAL)
local = importlib.util.module_from_spec(spec)
spec.loader.exec_module(local)
count = 0


def ok(condition, message):
    global count
    count += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def pins():
    found = re.findall(r"\]\(([^)#]+\.md)\)[^\n]*\n?\s*\*\*([0-9a-f]{40})\*\*",
                       NOTE.read_text())
    ok(len(found) == 9, "number of pinned inputs")
    for name, digest in found:
        data = (HERE / name).read_bytes()
        got = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        ok(got == digest, f"pin {name}")
    return len(found)


def slots(rng, parity, rows, fields=3):
    """Rows O + G + number: expand [L] with pair terms linear in each slot."""
    n, pos, src = len(parity), 0, []
    for p in parity:
        src.append(1 << pos if p else 3 << pos)
        pos += 1 if p else 2

    def element(p):
        return {m << pos: Q(rng.randint(-3, 3)) for m in range(1 << fields)
                if bin(m).count("1") % 2 == p and rng.random() < 0.6}

    kinds = [("O", "G") if i < rows else ("O",) for i in range(n)]
    terms = {}
    for size in range(1, n + 1):
        for a in itertools.combinations(range(n), size):
            for kind in itertools.product(*(kinds[i] for i in a)):
                terms[a, kind] = element(sum(parity[i] for i in a) % 2)
    number = [Q(rng.randint(-4, 4)) if i < rows and not parity[i] else Q(0)
              for i in range(n)]

    def tee(a):
        out = {0: Q(1)}
        for i in a:
            out = local.mul(out, {src[i]: Q(1)})
        return out

    def product(choice, labels, shift):
        """[labels] with the kind choice[i] ('*' is O + G) in each slot."""
        e = {}
        for (a, kind), v in terms.items():
            if set(a) <= set(labels) and all(choice[i] in ("*", k)
                                             for i, k in zip(a, kind)):
                e = local.add(e, local.mul(tee(a), v))
        for i in labels:
            if shift and number[i]:
                e = local.add(e, {src[i]: number[i]})
        z = local.exp(e, n)
        mask, low = sum(src[i] for i in labels), (1 << pos) - 1
        return {k & ~low: v for k, v in z.items() if k & low == mask}

    everything = tuple(range(n))
    left = product("*" * n, everything, True)
    right, main = {}, {}
    for choice in itertools.product(*(("O", "G", "1") if i < rows else ("O",)
                                      for i in range(n))):
        rest = tuple(i for i in everything if choice[i] != "1")
        weight = Q(1)
        for i in everything:
            if choice[i] == "1":
                weight *= number[i]
        if weight:
            part = product(choice, rest, False)
            right = local.add(right, part, weight)
            if "G" not in choice:
                main = local.add(main, part, weight)
    ok(left == right, "slot expansion (2)")
    # The main term of (6) is the product with O minus its number in each slot.
    ok(main == product("O" * n, everything, True), "main term of (6)")


def exponents(rng):
    """Scalar model of the recursion behind (7), in units M_{0,l}^(w_A-4).

    The units turn the forcing, the linear step and the upward sum into pure
    numbers.  That they do is an identity between exponents, checked exactly.
    """
    big, worst, control = 3.0 ** 8, 0.0, 0.0
    for trial in range(80):
        n = rng.choice((2, 3))
        gain = [True] + [rng.random() < 0.5 for _ in range(n - 1)]
        dims = [Q(rng.randint(8, 24), 2) if g else Q(rng.randint(6, 20), 2)
                for g in gain]

        def weight(a):
            return 4 + sum(dims[i] - 4 for i in a)

        for top in (6, 12, 18):
            def omega(level):
                return big ** (-(top - level) / 20)

            size = {}
            for m in range(1, n + 1):
                for a in itertools.combinations(range(n), m):
                    w, mixed = weight(a), any(gain[i] for i in a)
                    if m == 1:
                        size[a] = [omega(l) if mixed else 1.0
                                   for l in range(top + 1)]
                        continue
                    splits = [p for p in partitions(a) if len(p) > 1]
                    for p in splits:
                        ok(sum(weight(x) - 4 for x in p) == w - 4, "exponents add")
                    # Linear step with zero readings through w, and (w+1)-Taylor.
                    ok(4 - (w + 1) + (w - 4) == -1, "linear step")
                    ok(4 + (w - 4 + Q(1, 20)) - (w + 1) == -Q(19, 20), "scalars")
                    q = [0.0] * (top + 1)
                    for l in range(top - 1, -1, -1):
                        force = 0.0
                        for p in splits:
                            term = 1.0
                            for x in p:
                                term *= size[x][l + 1]
                            force += term
                        q[l] = q[l + 1] / big + force
                    size[a] = [q[l] + sum(q[:l]) for l in range(top + 1)]
                    ratio = max(size[a][l] / (big ** (l / 10) * omega(l))
                                for l in range(top + 1))
                    if mixed:
                        worst = max(worst, ratio)
                        ok(ratio < 60, "bound (7)")
                    else:                # without a remainder there is no gain
                        control = max(control, ratio)
    ok(control > 1000, "the model cannot see a missing gain")
    return worst, control


def partitions(a):
    if not a:
        yield ()
        return
    head, rest = a[0], a[1:]
    for size in range(len(rest) + 1):
        for more in itertools.combinations(rest, size):
            left = tuple(i for i in rest if i not in more)
            for tail in partitions(left):
                yield ((head,) + more,) + tail


def main():
    rng = random.Random(20261229)
    pinned = pins()
    patterns = 0
    for n in (2, 3, 4):
        for parity in itertools.product((0, 1), repeat=n):
            for rows in range(1, n + 1):
                local.expansion(rng, parity, rows, 4 if n == 4 else 5)
                patterns += 1
                if n < 4:
                    slots(rng, parity, rows)
    ok(patterns == 8 + 24 + 64, "number of parity patterns")
    worst, control = exponents(rng)
    print(f"PASS: {count + local.count} checks, {pinned} pinned inputs, "
          f"{patterns} parity patterns, recursion ratio {worst:.2f} "
          f"(without a remainder {control:.0f})")


if __name__ == "__main__":
    sys.exit(main())
