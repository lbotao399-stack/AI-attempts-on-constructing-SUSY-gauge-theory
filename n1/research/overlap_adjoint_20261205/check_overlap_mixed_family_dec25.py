"""Exact finite tests of raw (1), family §2 and saturation (1)–(3).

OpenAI Codex GPT-6 /root under Li Botao, 25 December 2026 UTC.
Only polynomial identities at these specializations modulo 1009 are tested.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy

here = Path(__file__).parent
eq = runpy.run_path(str(here / "check_overlap_mixed_equation_dec25.py"))
P, unit, frame, transpose, mul, mat, sign, charge, wedge, read_all, block, multiply = (
    eq[k] for k in "P unit frame transpose mul mat sign charge wedge read_all block multiply".split()
)
stats = Counter()
n = 8
C = mat(n, n, lambda i, j: charge(n, i, j))
Ci = mat(n, n, lambda i, j: -C[i][j])


def check(name, condition):
    if not condition:
        raise ValueError((name, dict(stats)))
    stats[name] += 1


def push(rows, poly):
    """Source substitution on every slot of an exterior polynomial."""
    cols = transpose(rows)
    result = Counter()
    for mask, x in poly.items():
        if not x:
            continue
        term = {0: x}
        while mask and term:
            i = mask.bit_length()-1
            term = multiply(cols[i], term)
            mask ^= 1 << i
        result.update(term)
    return {k: v % P for k, v in result.items() if v % P}


def exponential(poly, form, drop=None):
    """Product over independent even, square-zero pair terms."""
    out = poly.copy()
    for i, row in enumerate(form):
        for j in range(i+1, len(row)):
            if not row[j] or (drop and drop(i, j)):
                continue
            pair = (1 << i) | (1 << j)
            between = (1 << j) - (1 << (i+1))
            add = {k | pair: sign((k & between).bit_count())*x*row[j]
                   for k, x in out.items() if not k & pair}
            for k, x in add.items():
                out[k] = (out.get(k, 0)+x) % P
    return {k: v for k, v in out.items() if v}


def skew_test(matrix):
    check("skew", all((row[j]+matrix[j][i]) % P == 0
                      for i, row in enumerate(matrix) for j in range(len(row))))


def berezin(D, F, ordinary, noise):
    """Augmented Pfaffians before completing the square, including CD at rank loss."""
    FD = mul(F, D)
    rows = FD+ordinary
    size = len(rows)
    direct = [[0]*(size+n) for _ in range(size+n)]
    self_form = mul(mul(FD, Ci), transpose(F))
    for i, row in enumerate(rows):
        direct[i][size:] = row
        for j in range(n):
            direct[size+j][i] = -row[j]
    for i in range(2):
        for j in range(2):
            direct[i][j] = -self_form[i][j]
            direct[2+i][2+j] = noise[i][j]
    for i, row in enumerate(mul(C, D)):
        direct[size+i][size:] = row
    skew_test(direct)

    @lru_cache(None)
    def pf(mask):
        if not mask:
            return 1
        a = mask & -mask
        rest = mask ^ a
        i = a.bit_length()-1
        r = 0
        t = rest
        s = 1
        while t:
            b = t & -t
            coefficient = direct[i][b.bit_length()-1]
            if coefficient:
                r += s*coefficient*pf(rest ^ b)
            t ^= b
            s = -s
        return r % P

    fields = ((1 << n)-1) << size
    result = {k: pf(fields | k) for k in range(1 << size) if not k.bit_count() % 2}
    pf.cache_clear()
    return result


def test(seed, rank, flip):
    def occupied(z):
        f = transpose(frame(n, seed, z))
        if seed == 0 and flip:
            # Exchange two pairs between bands, retaining rank.
            f = f[4:]+f[:4]
        return f[:rank]

    W, Wbar = occupied(unit), occupied(-unit)
    projection = mul(transpose(W), Wbar) if W else [[0]*n for _ in range(n)]
    D = mat(n, n, lambda i, j: projection[i][j] if i < 4 else
            int(i == j)-projection[i][j])
    centered = read_all(wedge(W))
    check("sector", all(not x or (k & 15).bit_count()-(k >> 4).bit_count() == 4-rank
                        for k, x in centered.items()))
    bt = block([[1, seed+1], [3, -1]])
    bs = block([[2, -1], [seed, 1]])
    lower = block([[3, 1], [1, 2]])
    # Four same-chirality slots and two opposite slots, with two observing levels.
    ix = [0, 1, 2, 3, 4, 5] if not flip else [4, 5, 6, 7, 0, 1]
    level = mul(lower, bs)
    mixed = [(level if i % 4 < 2 else bs)[i] for i in ix]
    raw_rows = mul(mixed, bt)
    first = push(bt, centered)
    smaller = push(bs, first)
    check("composed ket", smaller == push(mul(bs, bt), centered))
    check("joint levels", push(mixed, first) == push(raw_rows, centered))
    check("projected sector", all((k & 15).bit_count()-(k >> 4).bit_count() == 4-rank
                                  for k in smaller))

    # Lift two measured columns at widths 1,3,9. The fine coefficients
    # include sqrt(a) for ordinary and 1/sqrt(a) for equation fields.
    r = pow(3+seed, -1, P)
    cols = [mat(2, n, lambda i, j: (13+i+seed)*(j+k+1)**(2+i)
                + (j+2)**(k+1) + (i+1)*k) for k in range(3)]
    v = mat(2, n, lambda i, j: sum(vk[i][j] for vk in cols))
    ordinary = mat(2, n, lambda i, j: r*v[i][j])
    F = mat(2, n, lambda i, j: (seed+3)*(v[1-i][j]+(i+j+5)**3))
    noise = [[0]*2 for _ in range(2)]
    for k in (1, 2):
        lift = mat(2, n, lambda i, j: sum(vk[i][j] for vk in cols[k:]))
        term = mul(mul(lift, Ci), transpose(lift))
        noise = mat(2, 2, lambda i, j: noise[i][j]+r*r*3**(k-1)*term[i][j])
    by_width = sum((min(3**k, 3**l)-1)//2*mul(mul(c, Ci), transpose(d))[0][1]
                   for k, c in enumerate(cols) for l, d in enumerate(cols))
    check("shared births", noise[0][1] == by_width*r*r % P)
    direct = berezin(D, F, ordinary+raw_rows, noise)

    # Restore all three contacts on the open ket before the final selection.
    stacked = F+ordinary+bt
    p = len(stacked)
    pairs = mul(mul(stacked, Ci), transpose(stacked))
    form = mat(p, p, lambda i, j: 0 if max(i, j) < 2 else pairs[i][j]+(
        noise[i-2][j-2] if min(i, j) >= 2 and max(i, j) < 4 else 0))
    skew_test(form)
    initial = push([[0]*n]*2+ordinary+bt, centered)
    evaluate = mat(10, p, lambda i, j: int(i == j) if i < 4 or j < 4 else mixed[i-4][j-4])
    base = push(evaluate, initial)
    final = push(evaluate, exponential(initial, form))
    full_form = mul(mul(evaluate, form), transpose(evaluate))
    check("two-ended contact", final == exponential(base, full_form))
    for k in range(1 << 10):
        x = direct.get(k, 0)
        check("raw Pfaffian", x == final.get(k, 0))
        if not x:
            continue
        stats["nonzero"] += 1
        stats["zero vacuum"] += int(not direct[0])
        stats["accidental"] += int(not direct[0] and rank == 4)
        stats["all three groups"] += int(bool(k & 3 and k & 12 and k >> 4))
        stats["four saturated"] += int(k == 0xf0 and abs(4-rank) == 4)
    for name, drop in (("equation-output", lambda i, j: i < 2 and j >= 4),
                       ("ordinary-output", lambda i, j: 2 <= i < 4 <= j),
                       ("output-output", lambda i, j: 4 <= i)):
        wrong = exponential(base, full_form, drop)
        stats[name] += sum(wrong.get(k, 0) != x for k, x in direct.items())


if __name__ == "__main__":
    for seed in (0, 1, 4, 7, 9):
        for rank in range(0, n+1, 2):
            for flip in (False, True):
                test(seed, rank, flip)
    for name in ("zero vacuum", "accidental", "all three groups", "four saturated",
                 "equation-output", "ordinary-output", "output-output"):
        check("coverage", stats[name] > 0)
    print("PASS", dict(stats), "mod", P)
