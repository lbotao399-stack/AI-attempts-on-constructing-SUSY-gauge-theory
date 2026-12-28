"""Finite source, path, parity and ordered incidence controls for issue 305."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import ceil, floor
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
INPUT = "7a3d0c13f28a10676cedc8ef61ead951d0fb5512"
PINS = {
    "overlap_unmasked_cycles": "edf73b27a42be4fba8eabeb44ab9922c2c657a81",
    "overlap_unmasked_parity": "48f4f2d75e485cc761621879b077489eaf8fb23c",
    "overlap_unmasked_paths": "98f06b5d4b49ec73924d374882fc102e2e5a05f1",
    "unmasked_review": "2858bc559ca9603449c50882f8bcd747fe0be224",
}
COUNTS = Counter()


def check(name, statement):
    if not statement:
        raise AssertionError(name)
    COUNTS[name] += 1


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    inputs = set()
    for stem, pin in PINS.items():
        path = HERE / (stem + "_dec28.md")
        check("pinned text", blob(path) == pin)
        text = path.read_text(encoding="utf-8")
        check("input", INPUT in text and "693327be07b624cd7c98344da10f6c6bab533fbb" in text)
        signature = "/root/folded_review" if stem == "unmasked_review" else "/root"
        check("signature", text.rstrip().endswith(signature + " under Li Botao."))
        check("displays", text.splitlines().count("$$") % 2 == 0)
        for link in re.findall(r"\]\(([\w./-]+\.md)\)", text):
            check("link", (HERE / link).is_file())
        for link, value in re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", text):
            check("local source", blob(HERE / link) == value)
            inputs.add(link)
    check("coverage", len(inputs) == 25 and COUNTS["local source"] == 32)


def turns():
    axes = range(4)
    for z in product(range(-3, 4), repeat=4):
        for h in (1, 3, 9, 27):
            corner = [x // h * h for x in z]
            p, grid, unit = corner[:], [h] * 4, h
            while unit > 1:
                unit //= 3
                for j in axes:
                    p[j] += ((z[j] - corner[j]) // unit % 3) * unit
                    grid[j] = unit
                    check("ternary floor", all(v == x // g * g for x, g, v in zip(z, grid, p)))
            check("ternary endpoint", tuple(p) == z)
            for split in (0, 1, 2, 5):
                a, b, c, t = (x-y for x, y in zip(z, corner))
                runs = (list(enumerate((a, b, c, t))) if not split else
                        [(1, b), (2, c), (0, max(a-split, 0)), (3, max(t-split, 0)),
                         (0, min(a, split)), (3, min(t, split))])
                p = corner[:]
                for j, length in runs:
                    p[j] += length
                    check("corner or clipped end", length >= 0 and all(
                        u == w or 0 <= x-u <= split for x, u, w in zip(z, p, corner)))
                check("positive endpoint", tuple(p) == z)
        for anchor, steps in (((-5, 8, -6, 2), 4), ((4, -3, 0, 5), 7)):
            p = list(anchor)
            for k in range(steps):
                for j in axes:
                    p[j] = ((2 * ((steps-k-1)*anchor[j]+(k+1)*z[j]) + steps) // (2*steps))
                    ns = [k + int(i <= j) for i in axes]
                    check("signed ray rounding", max(ns)-min(ns) <= 1 and all(
                        2 * abs(steps*p[i] - ((steps-ns[i])*anchor[i]+ns[i]*z[i])) <= steps
                        for i in axes))
            check("signed ray endpoint", tuple(p) == z)


def cycles():
    # 1D fixed-turn cycles with a contracting ray. Exercise discontinuities,
    # nonzero arrow tolerance, negative grid offsets and large rounding steps.
    # The backward traversal solves all arrows except the last exactly.
    for p, off, step, anchor, (m, n), err in product(
            (1, 3, 9, 27, 81), (-2, 0, 4), (1, 3, 9), (-17, 11),
            ((0, 4), (1, 4), (2, 3), (7, 8)), (0, 1, 2)):
        def grid(x, q):
            return off + (x-off)//q*q

        def ray(x):
            return (2*((n-m)*anchor+m*x)+n)//(2*n)

        # x witnesses grid_p(y), y witnesses grid_step(z), z witnesses ray(x).
        # Rotate so that x is the source of the largest rounding arrow.
        if step > p:
            p, step = step, p
        b = err+1
        half = Q(3*(b+p)*n, n-m)
        lo, hi = ceil(anchor-half), floor(anchor+half)
        seeds = set()
        for i in range((lo-b-off)//p, (hi+b-off)//p+1):
            seeds.update(range(off+i*p-b, off+i*p+b+1))
        selected = {x for x in seeds if lo <= x <= hi}
        bound = (ceil(12*n/(n-m)) + 4)*(2*b+1)
        check("interval and grid pruning", len(selected) <= bound)
        if p <= b:
            check("small-step interval", hi-lo <= 12*b*n//(n-m))
        out = set()
        offsets = range(-err, err+1)
        for x in range(-42, 43):
            for dz in offsets:
                z = ray(x)+dz
                for dy in offsets:
                    y = grid(z, step)+dy
                    if abs(x-grid(y, p)) <= err:
                        check("contracting interval", abs((n-m)*(x-anchor)) <= 3*n*(b+p))
                        check("actual seed retained", x in selected)
                        out.add((x, y, z))
        check("backward propagation", len(out) <= len(selected)*(2*err+1)**2)
        if err:
            check("nonvacuous interval test", any(lo <= x <= hi for x in selected))
    # A forward-only grid cycle cannot have large diameter at bounded error.
    for triple in product(range(-5, 6), repeat=3):
        if all(triple[i] <= triple[(i+1) % 3]+1 for i in range(3)):
            check("grid-only diameter", max(triple)-min(triple) <= 3)


def parity():
    for size in (1, 3, 5, 7, 9):
        for side in product((0, 1), repeat=size):
            check("unique odd factor", sum(side) % 2 + (size-sum(side)) % 2 == 1)
    for n in range(1, 5):
        for data in product(range(4), repeat=2*n):
            left, right = data[:n], data[n:]
            joined = sum((x+y) % 2 for x, y in zip(left, right))
            check("group norm", 5**joined <= 5**sum(x % 2 for x in data))
    check("odd reading gain", Q(14, 5)/2 == Q(7, 5))


def parts(n, least=2):
    # A partition describes lengths of all small cycles in one component.
    yield ()
    for k in range(least, n+1):
        for tail in parts(n-k, k):
            yield (k,) + tail


def components():
    minimum = None
    for n in range(1, 13):
        for lengths in parts(n):
            loss = Q(n-sum(lengths), 4) + sum(4 + Q(k-1, 4) for k in lengths)
            for degree, eq, out_eq, out_ord in product((0, 1, 3), range(2), range(n+1), range(n+1)):
                ordinary = n-eq-out_eq-out_ord
                if ordinary < 0 or degree < eq:
                    continue
                cost = (3*eq + 5*ordinary + 8*out_eq + 10*out_ord - int(degree > 0))*Q(1, 2)
                before = cost-loss
                for hits in range(min(ordinary, degree-eq)+1):
                    saved = degree-eq-hits + ordinary-hits
                    after = before
                    if before < Q(1, 4):
                        check("exceptional type", lengths in ((2,), (2, 2)) and eq == 1
                              and not out_eq+out_ord and ordinary in (1, 3))
                        check("odd coordinates", saved >= 1 and saved % 2 == 1)
                        after += Q(7, 5)
                        check("repaired margin", after >= Q(13, 20))
                    check("eligible component", after >= Q(1, 4) > Q(1, 5))
                    minimum = after if minimum is None else min(minimum, after)
    check("sharp finite minimum", minimum == Q(1, 4))
    for k, expected in ((2, -Q(7, 20)), (3, -Q(1, 2))):
        check("excluded cubic", Q(3*k-1, 2) - 4 - Q(k-1, 4) + Q(7*(3-k), 5) == expected)


def sign(seq):
    return (-1)**sum(x > y for x, y in combinations(seq, 2))


def ordered():
    # Each direct term has even degree (theta_i, source_j). Verify that
    # interleaving extractions leaves the block signs and one source shuffle.
    for slots in ((1,), (3,), (1, 3), (3, 1), (3, 3)):
        n = sum(slots)
        for perm in permutations(range(n)):
            word = [t for i, j in enumerate(perm) for t in (i, n+j)]
            check("contact sign", sign(word) == (-1)**(n*(n-1)//2)*sign(perm))
            if len(slots) == 2:
                a, b = slots
                x, y = perm[:a], perm[a:]
                crossings = sum(i > j for i in x for j in y)
                check("two occurrences", sign(word) ==
                      (-1)**(a*b+crossings)*sign(word[:2*a])*sign(word[2*a:]))
        for kinds in product((0, 1), repeat=n):
            direct = [sum(kinds[sum(slots[:r]):sum(slots[:r+1])]) for r in range(len(slots))]
            check("partial sum once", int(any(x >= 2 for x in direct))
                  + int(all(x <= 1 for x in direct)) == 1)
    check("three ordered replacements", sign([0, 3, 1, 4, 2, 5]) == -1)


if __name__ == "__main__":
    sources()
    turns()
    cycles()
    parity()
    components()
    ordered()
    for name, count in sorted(COUNTS.items()):
        print(name, count)
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups")
    print("Finite controls only. No certification of analytic estimates or limits.")
