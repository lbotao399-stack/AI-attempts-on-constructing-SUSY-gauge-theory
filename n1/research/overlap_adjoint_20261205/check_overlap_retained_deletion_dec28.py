#!/usr/bin/env python3
"""Finite checks for the retained Ward comparisons in Issue 305.

The estimates in the three signed derivations use the cited analytic inputs.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re

COUNT = Counter()
ROOTS = [
    "overlap_equation_groups_dec27.md",
    "overlap_equation_output_dec27.md",
    "overlap_retained_deletion_dec28.md"
]
PINS = {
    "overlap_absolute_incidence_dec27.md": "e70debad426b8097ac39889fa02a54cab85f3ee5",
    "overlap_absolute_ward_dec27.md": "b32307c546a36d3abd8fbba5aa6858bae6acee8d",
    "overlap_coincident_marks_joint_dec26.md": "a3348140cdf037f67baf19cd973978ded77665be",
    "overlap_coincident_marks_source_dec26.md": "4a7b02bd999b354ad9bae84ba4b2abece8858b4b",
    "overlap_complete_breaking_dec26.md": "5a929d45142dc5b2042a37236fb186f63c0bc7cb",
    "overlap_composite_contacts_dec25.md": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_division_local_dec24.md": "4eaabd8fabdb19f3d377fe7701b94e11e091efe7",
    "overlap_division_retained_dec24.md": "59e21bc5fe4d4585840a014a9160bcfbcc16b8d2",
    "overlap_equation_application_dec27.md": "dec450381688d2fd4f7a8bd12cf6a28cea29098d",
    "overlap_equation_cells_dec27.md": "af4875a1a1c794cbd60fcc41e5de0e926ca04fb3",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_contacts_dec27.md": "6cedeb16068724934f00b64d74d5d7a1912d32c1",
    "overlap_equation_gauge_dec27.md": "232e958729f7372077482b5c6c944956b7b68348",
    "overlap_equation_groups_dec27.md": "fb03f551e801c4294378a842577be1d21799a112",
    "overlap_equation_hits_dec27.md": "aaa6602a288cf37a07038f4ee8e9718a9e2f71b0",
    "overlap_equation_odd_dec27.md": "eb2617f87a52fc28c5c80def4ffeed5c94dbc218",
    "overlap_equation_output_dec27.md": "4c774a49316f83f6f41c1f94b79fc7882073fef5",
    "overlap_equation_probes_dec27.md": "2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_microscopic_marks_graph_dec26.md": "634e9b24acb79b9589793c1cc9b97306c9a27d8e",
    "overlap_microscopic_marks_paths_dec26.md": "81a2c532adc7f1fc7f9876c390b4c3911c732cd9",
    "overlap_mixed_saturation_dec25.md": "1972710290d70692250ab243de52412510168aec",
    "overlap_occupied_words_dec24.md": "72170af7001bbbb355ebe1409d7f09eb4df5b1f1",
    "overlap_original_current_hybrid_dec27.md": "447ccfffabbbf4103f96167ce1f398de064e2c30",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_reconstruction_release_dec27.md": "11b7924b4e19107648f7b350fa9fd15cd46f6103",
    "overlap_retained_deletion_dec28.md": "7ca6b569683ff28e9a5744b371f5eec95c9c5f27",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_supercurrent_separated_dec25.md": "c7243f773b7215c5e43a3654569860108ad099b8"
}


def check(name, fact, *data):
    if not fact:
        raise AssertionError((name, *data))
    COUNT[name] += 1


def inputs():
    root = Path(__file__).resolve().parent
    for file, pin in PINS.items():
        data = (root / file).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin, file)
        if file in ROOTS:
            refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data.decode())
            check("reference count", len(refs) == data.count(b"* ["))
            for entry, blob in refs:
                check("source pins", PINS[entry] == blob, entry)


def blocks(items):
    if not items:
        yield ()
        return
    x, *rest = items
    for p in blocks(rest):
        yield ((x,),) + p
        for i, block in enumerate(p):
            yield p[:i] + (block + (x,),) + p[i+1:]


def cost(assignment, first):
    # One exponent at the cut per odd group in each entry.
    for partition in blocks(assignment):
        total = 0
        for block in partition:
            n = sum(i < first for i in block)
            degree = (n % 2) + ((len(block) - n) % 2)
            check("scalar charge", degree != 1 or (2*len(block)) % 4 == 2)
            check("double power is mixed", degree != 2 or 0 < n < len(block))
            total += degree
        yield total


def parity_at_cut():
    for first, second in ((1, 1), (1, 3), (3, 1), (3, 3), (1, 5), (3, 5)):
        n = first + second
        for mask in range(1 << n):
            left = tuple(i for i in range(n) if mask >> i & 1)
            right = tuple(i for i in range(n) if not mask >> i & 1)
            m = min(cost(left, first))
            k = min(cost(right, first))
            check("complementary paired lines", (m+k) == 2, left, right)


def cycles(m, lower=2):
    if not m:
        yield ()
    for n in range(lower, m+1):
        for rem in cycles(m-n, n):
            yield (n,) + rem


def powers():
    # Powers in Groups (4) and Full output (3)-(7).
    seen = set()
    for m in range(1, 27):
        for k in range(m+1):
            loss = F(3, 2) if (m-k) % 2 else F(3)
            for j in range(m+1):
                for sizes in cycles(m-j):
                    price = F(3, 2)*(j+k) + sum(F(5*l, 2)-4 for l in sizes)
                    check("cycle exponents",
                          price == F(m, 2)+j+2*sum(l-2 for l in sizes)+F(3*k, 2))
                    if price-loss < 1:
                        seen.add((m, k, j, sizes))
    check("exceptional records", seen == {
        (1, 0, 1, ()), (1, 1, 1, ()), (2, 0, 2, ()),
        (2, 0, 0, (2,)), (4, 0, 0, (2, 2)), (6, 0, 0, (2, 2, 2))}, seen)
    for power in [F(5, 2)-F(1, 4)-F(3, 2), 4-F(1, 4)-3, 5-F(1, 4)-1-3]:
        check("split interval gain", power == F(3, 4))
    for q in (1, 2, 3):
        check("exceptional pair count", 5*q-(4*q-3)-3 == q)
        check("singlet gain", 5*q-4*q == q)
    # The endpoint chosen with larger coordinate sum. Offsets measured
    # from this endpoint to the other, in units of a terminal stretch.
    for diff in product(range(-4, 14), repeat=4):
        if sum(diff) <= 0:
            check("forward interval exclusion", max(diff) <= 12, diff)
    for x in range(1, 30):
        check("field conversion", (-1)**((2*x)*(2*x-1)//2)
              == -(-1)**((2*x-2)*(2*x-3)//2))


def sign(word):
    if len(set(word)) < len(word):
        return 0
    return (-1)**sum(i > j for k, i in enumerate(word) for j in word[k+1:])


def occupied():
    # The two-line blocks of Words section 2, including a zero vacuum
    # coefficient. Compute the source polynomial by all ordered pairings.
    # Compare the distinguished coefficient with the three separate
    # deletions. Equation rows contribute only through mixed forms.
    jmat = ((0, 1), (-1, 0))
    def inv(i, j):
        return (1 if i < 2 else -1) * jmat[i % 2][j % 2] if i//2 == j//2 else 0

    for c, s in ((1, 0), (0, 1), (F(3, 5), F(4, 5)), (F(5, 13), F(-12, 13))):
        def d(i, j):
            if i % 2 != j % 2:
                return 0
            return c*c if i//2 == j//2 else c*s*(1 if i < 2 else -1)

        def dc(i, j):
            return sum(d(i, h)*inv(h, j) for h in range(4))

        def phi(word):
            if not word:
                return c*c
            if len(word) == 2 and word[0]//2 != word[1]//2:
                return c*s*jmat[word[0] % 2][word[1] % 2]
            return -s*s*sign(word) if len(word) == 4 else 0

        rows = (("r", 0), ("z", 1), ("e", 1), ("r", 3),
                ("z", 2), ("e", 0), ("r", 1), ("z", 3))
        for rz, ez in product((False, True), repeat=2):
            def pair(x, y):
                a, i = x
                b, j = y
                if a == "u":
                    return dc(i, j) if b in ("r", "e") else 0
                if a == b == "r":
                    # A nontrivial skew birth matrix.
                    return inv(i, j) + 2*(i-j)
                if {a, b} == {"r", "e"} or ({a, b} == {"r", "z"} and rz) \
                        or ({a, b} == {"e", "z"} and ez):
                    return inv(i, j)
                return 0

            @lru_cache(None)
            def coefficient(unread, kept=()):
                if not unread:
                    return phi(kept)
                x, tail = unread[0], unread[1:]
                a, i = x
                if a == "u":
                    value = sum(d(i, h)*coefficient(tail, kept+(h,)) for h in range(4))
                elif a == "r" or a == "z":
                    value = coefficient(tail, kept+(i,))
                else:
                    value = 0
                for k, y in enumerate(tail):
                    p = pair(x, y)
                    if p:
                        value += (-1)**k*p*coefficient(tail[:k]+tail[k+1:], kept)
                return value

            for i in range(4):
                for length in range(1, len(rows)+1, 2):
                    for word in combinations(rows, length):
                        deletion = 0
                        for k, (a, j) in enumerate(word):
                            kernel = {"r": inv(i, j), "e": dc(i, j),
                                      "z": inv(i, j)-dc(i, j)}[a]
                            deletion += (-1)**k * kernel * coefficient(word[:k]+word[k+1:])
                        direct = coefficient((("u", i),)+word)
                        check("centered deletion with noise and mixed forms",
                              direct == deletion, c, i, word, direct, deletion)
            coefficient.cache_clear()


def comparison():
    # Coefficients in the ordered basis retained deletion, triple,
    # traceless current, trace. Independent of any asymptotic scaling.
    for q, ratio, trace in product((F(5, 6), F(1), F(11, 7)),
                                   (F(-2, 3), F(3, 2)), (F(2, 11), F(-4, 7))):
        e = [F(2, 5), F(-5, 7), F(11, 13), F(0), F(-1, 8)]
        e.append(q-1-sum(e))
        k2 = [F(3, 7), F(-1, 3), F(7, 8), F(0), F(-1, 5)]
        k1 = [F(-2, 5), F(-3, 4), F(4, 9), F(0), F(-3, 8)]
        k2.append(trace-sum(k2))
        k1.append(1/ratio+trace/2-1-sum(k1))
        gauge = (1/q, -1, 1/q, 1/q)
        result = [0]*4
        for i in range(6):
            p = (0, 0, -ratio*(k1[i]-k2[i]/2), -k2[i]/trace)
            raw = tuple(p[j]+e[i]*gauge[j]+(int(i == 5)+e[i])*(j == 1)
                        for j in range(4))
            check("exact coefficients", all(isinstance(x, (int, F)) for x in raw))
            check("one breaking row", raw == (e[i]/q, int(i == 5),
                  p[2]+e[i]/q, p[3]+e[i]/q))
            result = [x+y for x, y in zip(result, raw)]
        variation = (1-gauge[0], -gauge[1], -gauge[2], -gauge[3])
        check("Ward sum", tuple(x-y for x, y in zip(result, variation))
              == (0, 0, ratio, 0), q, ratio, result, variation)


if __name__ == "__main__":
    for test in (inputs, parity_at_cut, powers, occupied, comparison):
        test()
    for key, value in sorted(COUNT.items()):
        print(f"{key}: {value}")
    print(f"PASS {sum(COUNT.values())} exact finite checks in {len(COUNT)} groups")
    print("Uniform and limiting claims require the written estimates.")
