"""Finite controls for simultaneous breaking rows. No uniform estimate or grade."""
import hashlib
import re
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INPUT = "099b60a8552f05b6741ddae4538ebc90348ce12e"
ONE = "5037e2d94b340c8c76e82d4bbb906e989829982a"
NOTES = {
    "overlap_breaking_multiple_start_dec28.md": "331309faac151c79ba11f209c61ef911813e6c78",
    "overlap_breaking_multiple_rows_dec28.md": "48920715959bb98c7ecb04967ebad418c799a75e",
    "overlap_breaking_multiple_products_dec28.md": "e601c272cdd860351a63a6103559cb2939bde2b9",
    "overlap_breaking_multiple_cuts_dec28.md": "b2eac653458dbc85b3ea132cec2440ecf4d03118",
    "overlap_breaking_multiple_release_dec28.md": "b6a87af824408c37ca3ca3f570dda2d7204a3a8f",
    "overlap_breaking_multiple_averages_dec28.md": "36f952f57394c70196c4a27ee3ffef969b4c123a",
    "overlap_breaking_multiple_sites_dec28.md": "75387e15416917a6020e86a828ced895a453cea2",
    "overlap_breaking_multiple_columns_dec28.md": "e017064878290b71e8c93077b0da4cca19958126",
    "overlap_breaking_multiple_contacts_dec28.md": "0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c",
    "overlap_breaking_multiple_limits_dec28.md": "e76167f22358c31f20e99b2385e8594835aa8db6",
}
counts = Counter()


def check(label, test):
    if not test:
        raise AssertionError(label)
    counts[label] += 1


def provenance():
    def blob(name):
        data = (ROOT / name).read_bytes()
        return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()

    linked = set()
    for name, expected in NOTES.items():
        check("new note", blob(name) == expected)
        src = (ROOT / name).read_text(encoding="utf-8")
        check("inputs", all(s in src for s in [INPUT, ONE, "Li Botao", "GPT-6 /root"]))
        check("signature", src.rstrip().endswith("Signed by OpenAI Codex GPT-6 /root under Li Botao."))
        check("displays", src.count("$$") % 2 == 0 and "@@refs" not in src)
        names = re.findall(r"\]\(([\w.-]+\.md)\)", src)
        refs = re.findall(r"\]\(([\w.-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", src)
        check("reference coverage", names and names == [n for n, _ in refs])
        for target, pin in refs:
            check("reference blob", pin == blob(target))
            linked.add(target)
    print(len(NOTES), "new notes,", len(linked | NOTES.keys()), "distinct pinned files")


def collar():
    # Differentiate w^(1-j) times an ordered product of j derivatives of w.
    # Keys record derivative orders, values are the exact Leibniz coefficients.
    for hits in range(1, 8):
        terms = Counter({(1,) * hits: 1})
        for order in range(8):
            eps = F(1, 4 * (hits + order + 1))
            new = Counter()
            for word, coeff in terms.items():
                j = len(word)
                check("force order", sum(word) == hits + order and hits <= j <= hits + order)
                check("face power", 1 - j + j * (1 - eps) >= F(3, 4))
                if j > 1:
                    new[(1,) + word] += (1 - j) * coeff
                for i in range(j):
                    new[word[:i] + (word[i] + 1,) + word[i + 1:]] += coeff
            # At w=exp(x), the original product and every derivative equal exp(x).
            check("collar Leibniz", sum(terms.values()) == 1)
            terms = new


def rows():
    # Use each basis vector independently, including five unconstrained parts.
    # The sixth part is fixed by the total bare identity.
    for sign, q, r, z in product((-1, 1), (F(1), F(4, 3)), (F(2, 5), F(1)), (F(7, 3), F(-3, 2))):
        u2 = F(sign * 3, 7)  # hat u_2 / k_1
        u1 = 1 / r + u2 / 2
        e = [F(sign * i, 11) for i in range(-1, 4)]
        k = [(F(i, 7), F(i * i - 1, 13)) for i in range(-2, 3)]
        e.append(q - 1 - sum(e))
        k.append((u1 - 1 - sum(x for x, _ in k), u2 - sum(y for _, y in k)))
        h1, h2 = F(4, 3), F(sign * 2, 5)  # include a_r^4
        beta, lam = h1 + h2 / q, h2 / (q * z)
        for j in range(10):
            v = [F(int(i == j)) for i in range(10)]
            sharp, flat, E1, E2, O = v[:5]
            b = v[5:] + [r * sharp + z * (E1 - E2) - sum(v[5:])]
            P = [-r * (x - y / 2) * sharp - y / u2 * flat for x, y in k]
            err = [b[i] - P[i] - e[i] * z * E2 for i in range(6)]
            R = sharp + flat - sum(err)
            check("trace projection", sum(P) == (r - 1) * sharp - flat)
            check("relative sign", R == z * (q * E2 - E1))
            out1 = z / beta * (O + (h1 * E1 + h2 * E2 - O) - lam * R)
            out2 = (R + out1) / q
            check("two equations", (out1, out2) == (z * E1, z * E2))
            check("six parts", [P[i] + e[i] * out2 + err[i] for i in range(6)] == b)
            check("total identity", sum(b) - (out1 - out2) == r * sharp)
            check("combined row", out1 - out2 == (1 - 1 / q) * out1 - R / q)


def summation_by_parts():
    def lift(seq, i):
        turns, k = divmod(i, len(seq))
        return (-1 if turns % 2 else 1) * seq[k]

    def diff(seq):
        return [F(lift(seq, i + 1) - lift(seq, i - 1), 2) for i in range(len(seq))]

    for n in (3, 5, 9):
        basis = [[int(i == j) for i in range(n)] for j in range(n)]
        for u, v in product(basis, repeat=2):
            check("AP seam", sum(x * y for x, y in zip(diff(u), v)) ==
                  -sum(x * y for x, y in zip(u, diff(v))))
        # Joint test f(x,y) vanishes on x=y but its first partial need not.
        test = [[(i - j) * (i + j + 1) for i in range(n)] for j in range(n)]
        check("diagonal order", diff([row[j] for j, row in enumerate(test)]) !=
              [diff(row)[j] for j, row in enumerate(test)])

def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in partitions(n - 1):
        yield blocks + ((n - 1,),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (n - 1,),) + blocks[i + 1:]


def placement():
    for n in range(2, 8):
        dims = [F(9, 2), F(7, 2), F(3), F(11, 2), F(4), F(6), F(9, 2)][:n]
        for blocks in partitions(n):
            if len(blocks) < 2:
                continue
            check("mixed weight", sum(sum(dims[i] - 4 for i in block) for block in blocks)
                  == sum(dims) - 4 * n)
            for marked in range(n):
                check("marked forcing", sum(marked in b for b in blocks) == 1)
    # Noncommuting triangular transports. Project off a two-component lift
    # with a third, unread coordinate. Reconstruct every parent independently.
    for levels in range(1, 9):
        v = (F(0), F(0))
        for l in range(levels):
            L, t = 3 + 2 * (l % 3), (-1) ** l * (l + 1)
            z = (F(l + 2, 7), F(t, 11))
            x, y = [(s - h) / L**4 for s, h in zip(v, z)]
            child = (x - t * y, y) if l % 2 else (x, y - t * x)
            u, w = child
            back = (u + t * w, w) if l % 2 else (u, w + t * u)
            check("placement", [L**4 * s + h for s, h in zip(back, z)] == list(v))
            v = child
    check("downward loss", -1 + F(1, 10) / 2 + F(1, 20) == -F(9, 10))
    check("scalar sum", -F(9, 10) + F(1, 20) == -F(17, 20))


def letter(state, i, adjoint):
    # Canonical exterior left multiplication or its Hilbert adjoint.
    mask, c = state
    bit = 1 << i
    if bool(mask & bit) != adjoint:
        return mask, 0
    return mask ^ bit, c * (-1) ** (bin(mask & (bit - 1)).count("1"))


def read(state, word):
    for i, adjoint in reversed(word):
        state = letter(state, i, adjoint)
    return {state[0]: state[1]} if state[1] else {}


def exterior():
    for mask, i, j in product(range(32), range(5), range(5)):
        state = (mask, 1)
        adj = (i, True)
        for direction in (True, False):
            op = (j, direction)
            left = Counter(read(state, [adj, op]))
            left.update(read(state, [op, adj]))
            want = {mask: 1} if not direction and i == j else {}
            check("adjoint crossing", {k: v for k, v in left.items() if v} == want)
    for i, j, k in product(range(5), repeat=3):
        word = [(i, False), (j, False), (k, False)]
        reverse = [(a, True) for a, _ in reversed(word)]
        vector = read((0, 1), word)
        if len({i, j, k}) < 3:
            check("repeated letter", not vector)
        else:
            check("ordered adjoints", read(next(iter(vector.items())), reverse) == {0: 1})
            check("reversed sign", read(next(iter(vector.items())), reverse[::-1]) == {0: -1})


def cuts():
    for k in range(1, 17, 2):
        for charged in range(k + 1):
            odd = [i for i in (charged, k - charged) if i % 2]
            check("complementary readings", len(odd) == 1)
            check("odd charge", all(2 * t - odd[0] != 0 for t in range(odd[0] + 1)))
    for n in range(1, 9):
        for flags in product((0, 1), repeat=n):
            expansion, prev = [], 1
            for f in flags:
                expansion.append((1 - f) * prev)
                prev *= f
            expansion.append(prev)
            check("first success", sum(expansion) == 1 and expansion[flags.index(0) if 0 in flags else n])
    for n in range(1, 6):
        for ends in product(range(n + 1), repeat=3):
            required = {i for end in ends for i in range(end)}
            new_blocks = {i for i in ends if i < n}
            check("coincident failures", len(required - new_blocks) >= max(ends) - len(new_blocks))
    gain = F(14, 5) / 2
    check("one release", gain - F(1, 2) == F(9, 10))
    check("geometric mean", gain / 2 - F(1, 2) == F(1, 5))
    check("walk power", F(4, 3) - F(2, 5) == F(14, 15) < 1)
    check("thresholds", 0 < F(1, 100) < F(1, 40) < F(1, 20) < 2 * F(1, 20) < F(1, 5))
    check("scalar local", 2 * F(21, 10) - 4 == F(1, 5))
    for l in range(16):
        base = F(5, 2) if l else F(3, 2)
        radius = F(2, 5) if l >= 2 else F(9, 5) if l else F(4, 5)
        cost = base - radius
        check("local radii", cost == (F(21, 10) if l >= 2 else F(7, 10)))
        check("per-anchor margin", cost - F(3, 5) > F(1, 11))
        check("local pair reading", 2 * max(l, 1) * radius / 2 ==
              (F(2 * l, 5) if l >= 2 else F(9, 5) if l else F(4, 5)))

def terminal():
    # Input differences vs. differences of an entire surviving test.
    # The commutator must cancel in every untouched position, even if
    # the remaining arguments have a joint multiplier.
    n = 3
    points = list(product(range(n), repeat=3))
    axes = frozenset(range(3))

    def differentiate(f, i):
        out = {}
        for p in points:
            k = p[i]
            def shifted(d):
                turn, r = divmod(k + d, n)
                return (-1 if turn % 2 else 1) * f[p[:i] + (r,) + p[i + 1:]]
            out[p] = F(shifted(1) - shifted(-1), 2)
        return out

    def subsets(A):
        for k in range(len(A) + 1):
            yield from (frozenset(x) for x in combinations(sorted(A), k))

    def response(A, raw, proj, f, mult):
        out = dict.fromkeys(points, F(0))
        for D in subsets(A):
            arr = f
            for i in sorted(A - D):
                arr = differentiate(arr, i)
            arr = {p: mult[p] * arr[p] for p in points}
            for i in sorted(A):
                if i in D:
                    df = differentiate(arr, i)
                    arr = {p: raw[i] * arr[p] - proj[i] * df[p] for p in points}
                else:
                    arr = {p: proj[i] * arr[p] for p in points}
            for p in points:
                out[p] += arr[p]
        return out

    f = {(i, j, k): F(i + 2 * j * k - 3, i + k + 1) for i, j, k in points}
    raw = (2, -3, 7)
    for proj in [(1, -2, 3), (0, 5, -1)]:
        for touched in subsets(axes):
            mult = {p: 1 + sum(p[i] for i in touched)**2 for p in points}
            expected = response(touched, raw, proj, f, mult)
            for i in axes - touched:
                expected = {p: raw[i] * expected[p] for p in points}
            check("surviving contact restriction", response(axes, raw, proj, f, mult) == expected)
    g = {p: int(p[0] != p[1]) for p in points}
    exact = response({0}, (0,), (1,), f, g)
    check("nonzero commutator", any(exact.values()))


def paths():
    for k in range(1, 7):
        for levels in combinations(range(1, 8), k):
            sides = [3**l for l in levels]
            for h in sides:
                check("grid deletion", F(min(h**4, 1), h**2) <= 1)
            if k >= 2:
                for j in range(1, k):
                    check("grid cycle", F(sides[0]**4, sides[0]**2 * sides[j]**2) <= 1)
    check("outgoing equation", -F(1, 2) + F(5, 2) - F(1, 2) == F(3, 2))
    check("extra grid", 2 + (-4 + F(1, 4)) / 2 == F(1, 8))
    for k in range(1, 8):
        for j in range(k + 1):
            check("nonempty list", F(k, 2) + F(3 * j, 2) > F(1, 4))

def incidence():
    def multiply(entries):
        p = F(1)
        for x in entries:
            p *= x
        return p

    def transform(values, near, sign):
        return {B: sum(sign**len(L) * multiply(near[i] for i in L) * values[B.union(L)]
                       for L in values if B.isdisjoint(L)) for B in values}

    for n in range(1, 7):
        sets = [frozenset(x) for k in range(n + 1) for x in combinations(range(n), k)]
        data = {B: F(1 + sum(2**i for i in B), 7 + len(B)) for B in sets}
        for roots in range(1, 5):
            far = [multiply(1 - F((i + 2 * j) % 5, 4) for j in range(roots)) for i in range(n)]
            near = [1 - f for f in far]
            altered = transform(data, near, -1)
            check("left inverse", transform(altered, near, 1) == data)
            check("right inverse", transform(transform(data, near, 1), near, -1) == data)
            constant = {B: 1 for B in sets}
            check("masked column", transform(constant, near, -1)[frozenset()] == multiply(far))
    for n in range(1, 9):
        check("unassigned directions", sum((-1)**k * comb(n, k) for k in range(n + 1)) == 0)


if __name__ == "__main__":
    provenance()
    collar()
    rows()
    summation_by_parts()
    placement()
    exterior()
    cuts()
    incidence()
    terminal()
    paths()
    print("PASS", sum(counts.values()), "exact checks in", len(counts), "groups")
    print("Finite tests only. Analytic estimates, physical gap and grading are outside this check.")
