#!/usr/bin/env python3
"""Read the corrected route without overwriting the archived proof inputs.

Issue 305, Li Botao / OpenAI Codex GPT-6. The hashes check the identities
of the texts only. The separate finite calculations test the sign,
centering and powers used in the replacements, not the analytic estimates.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "overlap_joint_construction_jan01.md"
# Exact SHA-256 of the original input and the integrated text, in section order.
SOURCES = {
    "overlap_schedule_generation_dec26.md": (
        "c1466554e50fd544cd594e5a99ccae1926c11e1adccc169f18d561bbfc5a5aaa",
        "def368c497b8275d908106e5dcfc1e098434826bdb4774da1f6ec629616d28d2",
    ),
    "overlap_schedule_expansion_dec27.md": (
        "705d8c07353eeda7e88a490f1649423d5fe2ffbe7e50178e2763db6f1ff1b4d5",
        "d7b3cbfdeaf75596ff11f7d4048972f3621e2e8ab63a2e1f1c9caf6e05539c00",
    ),
    "overlap_schedule_expansion_operators_dec27.md": (
        "65fc091db5c7e857a1b4824f4464cf318c5ff1080cf6d2546efeeb64f5d7bb46",
        "91fefcd428ca73a4294d42e773fe5310e3ca426c95f2fda8c378e1ec53306282",
    ),
    "overlap_schedule_symmetry_dec26.md": (
        "8337f75cc5bba773708d08f52adad49a2e6ff09e918d151ca6402015c18c5e82",
        "d4e1f3655ac615cc10a7f20b7a3d34ee9fc1f9a3dd99a580fd9b319445e37f2a",
    ),
    "overlap_full_action_pair_dec26.md": (
        "cb49f4f98bac9d9a888b04e1991fd65aff7802e4c339beed0039f31fd0e44c6c",
        "0380832aa5d90226e1d6cfa0123e96d85f4f9564ade5b6bd245ca2ca2051ef5c",
    ),
    "overlap_original_current_generation_dec27.md": (
        "e793de29985bf902d470686e020f9ce78c7d37a8e8c9bec6716cd14530bbcd51",
        "e7a8f646ca9fa80b771c00025fef0543b9a2fa08c0b280b4e4299c96489c9acc",
    ),
    "../mass_gap_20261227/gap_periodic_functional_dec27.md": (
        "426be242ad19fa08215544b0680dd1d12110bbec7fc01fcb236666f8c42e1fd5",
        "569bdb8ac291cf325e026559861725469d0417633eb1106cf7c71f103b9a6e9f",
    ),
    "../mass_gap_20261227/gap_curl_locality_dec27.md": (
        "8734e4c08fb09d43fec0c5eadb78c2890d9a3e339b56baed621c20ba43cbe807",
        "d4fcb69bbd44311c28172cbd9717400e62a95c35301f3c7fe607613367d377c3",
    ),
}

BLOCK = re.compile(
    r"^<!-- replace (\S+) (\d+) (\d+) -->\n\n(.*?)\n\n<!-- end -->$",
    re.M | re.S,
)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def corrected_texts():
    markdown = NOTE.read_text(encoding="utf-8")
    edits = defaultdict(list)
    for name, first, last, replacement in BLOCK.findall(markdown):
        edits[name].append((int(first) - 1, int(last), replacement + "\n"))
    require(markdown.count("<!-- replace ") == markdown.count("<!-- end -->") ==
            sum(map(len, edits.values())) == 22, "missing correction")
    require(list(edits) == list(SOURCES), "section order or source changed")
    results = []
    for name, (before, after) in SOURCES.items():
        original = (ROOT / name).read_bytes()
        require(sha256(original).hexdigest() == before, f"changed original: {name}")
        lines = original.decode().splitlines(keepends=True)
        output = []
        pos = 0
        for start, stop, text in edits[name]:
            require(pos <= start < stop <= len(lines), (name, start, stop))
            output.extend(lines[pos:start])
            output.append(text)
            pos = stop
        output.extend(lines[pos:])
        corrected = "".join(output)
        require(sha256(corrected.encode()).hexdigest() == after,
                f"changed corrected text: {name}")
        results.append(corrected)
    return results


def ordered_partitions(n):
    """Insert the last position either in a block or in a new block."""
    if not n:
        yield ()
        return
    for blocks in ordered_partitions(n - 1):
        for j in range(len(blocks) + 1):
            yield blocks[:j] + ((n - 1,),) + blocks[j:]
        for j, block in enumerate(blocks):
            yield blocks[:j] + (block + (n - 1,),) + blocks[j + 1:]


def check_signs():
    total = 0
    for size in range(1, 6):
        for blocks in ordered_partitions(size):
            for bits in product((0, 1), repeat=size):
                # Direct odd-letter word: source i = 2*i, field i = 2*i+1.
                # Within each block all sources precede the field coefficient.
                word = [2*i + kind for b in blocks for kind in (0, 1)
                        for i in b if bits[i]]
                # Move sources left in position order, leaving the field
                # coefficients in the prescribed block order.
                swaps = 0
                for place, letter in enumerate(sorted(x for x in word if not x % 2)):
                    pos = word.index(letter)
                    swaps += pos - place
                    word.insert(place, word.pop(pos))
                block_sign = sum(comb(sum(bits[i] for i in b), 2) for b in blocks)
                final_sign = comb(sum(bits), 2)
                odd = [i for b in blocks for i in b if bits[i]]
                permutation = sum(i > j for k, i in enumerate(odd) for j in odd[k+1:])
                require((swaps + block_sign + final_sign - permutation) % 2 == 0,
                        (blocks, bits))
                total += 1
    return total


def check_centering():
    # Algebra only. Include a signed mean and two nonzero singleton shifts.
    for a, b in ((Q(1, 3), Q(2, 3)), (Q(2), Q(-1))):
        def mean(v):
            return a * v[0] + b * v[1]

        def center(v):
            return [x - mean(v) for x in v]

        u, v = [Q(-3), Q(6)], [Q(5), Q(2)]
        lhs = center([x*y for x, y in zip(center(u), center(v))])
        for n1, n2 in product(range(-2, 3), repeat=2):
            x, y = [z-n1 for z in u], [z-n2 for z in v]
            shifted = center([s*t for s, t in zip(x, y)])
            rhs = [p - mean(x)*t - mean(y)*s
                   for p, s, t in zip(shifted, center(x), center(y))]
            require(lhs == rhs, (a, b, n1, n2))
    # A pair of separate limit selections need not be a joint choice.
    joint = {(1, -1), (-1, 1)}
    require(all(1 in axis for axis in zip(*joint)) and (1, 1) not in joint,
            "bad simultaneous selection control")


def check_powers():
    eps = Q(1, 100)
    loss = 3*eps/2 + 2*eps
    require(7-6-loss == Q(193, 200) > Q(9, 10), "vacuum vector exponent")
    for w in (Q(i, 2) for i in range(6, 32)):
        theta = w + 3 - eps
        for n in range(10):
            for s in range(n + 1):
                require(Q(n, 2) + n*(theta-Q(1, 2)) - (n-s)*theta == s*theta,
                        (w, n, s))
        for k in range(1, 9):
            for size in range(1, k + 1):
                weights = [(1, size, theta-eps/2), (size, size, size*theta)]
                weights += [(1+size-j, size, (size-j)*theta) for j in range(1, size)]
                require(all(p <= k and h <= k and g >= theta-eps/2
                            for p, h, g in weights), (k, size))
                require(2 + sum(comb(size, j) for j in range(1, size)) == 2**size,
                        size)
    for j in range(8):
        require(Q(1, 2)+j+Q(3, 2)-1 == j+1, "boost power")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", type=int, choices=range(1, len(SOURCES)+1),
                        help="print a full corrected text by section number")
    args = parser.parse_args()
    texts = corrected_texts()
    signs = check_signs()
    check_centering()
    check_powers()
    if args.show:
        sys.stdout.write(texts[args.show-1])
    else:
        print(f"PASS {len(texts)} sources, 22 replacements, {signs} ordered signs,"
              " centering, joint-choice control and powers")


if __name__ == "__main__":
    main()
