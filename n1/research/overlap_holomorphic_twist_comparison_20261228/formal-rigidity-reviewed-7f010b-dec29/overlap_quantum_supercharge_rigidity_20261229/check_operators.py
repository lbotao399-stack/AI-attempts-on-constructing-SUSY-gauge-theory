"""Exact checks of operators.md: covariant words, traces for all N, the planar rule and count, and the table.

    python3 -I -B check_operators.py --jobs 9
"""
import argparse
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "overlap_bf_quadratic_jets_20261229"), str(HERE)]
from act_physical import parse, physical  # noqa: E402
from fans import fan, fan_moment  # noqa: E402
from pure_bf import Jet, accumulate, add, split, sub  # noqa: E402
from traces import B, C, apply, clean, d, normal, poly, put, total  # noqa: E402


def ok(value, what):
    if not value:
        raise SystemExit(f"FAIL {what}")
    return 1


# 1. The Lemma. Words in D, E (derivatives), w, W (gauginos times -2) and f, as strings.

def lin(*terms):
    out = {}
    for c, p in terms:
        for k, v in p.items():
            out[k] = out.get(k, 0)+c*v
    return {k: v for k, v in out.items() if v}


def odd(p):
    return sum(x in "wW" for x in next(iter(p))) % 2 if p else 0


def bracket(p, q):
    s = -1 if odd(p) and odd(q) else 1
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            out[a+b] = out.get(a+b, 0)+x*y
            out[b+a] = out.get(b+a, 0)-s*x*y
    return {k: v for k, v in out.items() if v}


def charge(p):
    out = {}
    for k, v in p.items():
        s = 1
        for i, x in enumerate(k):
            if x in "DE":
                w = k[:i]+("w" if x == "D" else "W")+k[i+1:]
                out[w] = out.get(w, 0)+s*v
            elif x in "wW":
                s = -s
    return {k: v for k, v in out.items() if v}


def z_bracket(p, q, top):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            if sum(a)+sum(b) <= top:
                out[add(a, b)] = lin((1, out.get(add(a, b), {})), (1, bracket(x, y)))
    return {k: v for k, v in out.items() if v}


def lemma(top):
    zd = {(1, 0): {"D": Q(1)}, (0, 1): {"E": Q(1)}}

    def series(start, shift):
        out, now = {}, start
        for k in range(top+1):
            for e, x in now.items():
                out[e] = lin((1, out.get(e, {})), (Q(1, factorial(k+shift)), x))
            now = z_bracket(zd, now, top)
        return out
    b = series({(0, 0): {"f": Q(1, 4)}}, 0)
    c = series({(1, 0): {"w": Q(1)}, (0, 1): {"W": Q(1)}}, 1)
    for x, factor in ((b, 1), (c, Q(1, 2))):
        left = {k: charge(v) for k, v in x.items() if charge(v)}
        right = {k: lin((factor, v)) for k, v in z_bracket(c, x, top).items()}
        ok(left == right and left, "Lemma")
    return 2


# 2. Traces against SU(2) components, with t_a = e_a/2 for the quaternion units.

def times(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


@cache
def trace(colours):
    p = (Q(1), 0, 0, 0)
    for a in colours:
        p = times(p, tuple(Q(i == a+1, 2) for i in range(4)))
    return 2*p[0]


def components(p, scale):
    out = {}
    for word, c in p.items():
        flat = [x for t in word for x in t]
        value = scale*sum(v*Q(2)**q for q, v in c.items())
        for colours in product(range(3), repeat=len(flat)):
            v, at = value, 0
            for t in word:
                v *= trace(colours[at:at+len(t)])
                at += len(t)
                if not v:
                    break
            if v:
                accumulate(out, tuple(Jet(x[0], a, x[1]) for x, a in zip(flat, colours)), v)
    return out


def random_word(rng, lengths, ghosts, derivatives):
    size = sum(lengths)
    for _ in range(50):
        chosen = set(rng.sample(range(size), ghosts))
        index = [[0, 0] for _ in range(size)]
        for _ in range(derivatives):
            index[rng.randrange(size)][rng.randrange(2)] += 1
        flat = [(C if i in chosen else B, tuple(index[i])) for i in range(size)]
        traces, at = [], 0
        for n in lengths:
            traces.append(tuple(flat[at:at+n]))
            at += n
        p = poly(*traces)
        if p:
            return p
    return {}                                # for instance tr(c c) = 0


def against_components(job):
    lengths, ghosts, derivatives, seed = job
    p = random_word(random.Random(f"{job}"), lengths, ghosts, derivatives)
    base, done = components(p, 1), 0
    for n in range(min(4, sum(lengths))):
        done += ok(components(apply(n, p), Q(1, 2)**n) == fan(n, base, relative=False), f"SU(2) {p} {n}")
    return done


# 3. The square of the charge for all N.

def nilpotent(job):
    lengths, ghosts, derivatives, m = job
    p = random_word(random.Random(f"{job}"), lengths, ghosts, derivatives)
    return bool(p) and ok(not total(*(apply(i, apply(m-i, p)) for i in range(m+1))), f"square {p} {m}")


# 4. The planar rule (8), in units k = 1.

def planar(n, word):
    out = {}
    for t, letters in enumerate(word):
        size = len(letters)
        for start in range(size):
            if size < n+1:
                break
            turned = letters[start:]+letters[:start]
            turn = -1 if sum(x[0] for x in letters[:start]) % 2 and sum(x[0] for x in letters[start:]) % 2 else 1
            run, rest = turned[:n+1], turned[n+1:]
            ghosts = sum(x[0] for x in run)
            if ghosts > 1:
                continue
            before = -1 if sum(x[0] for u in word[:t] for x in u) % 2 else 1
            for choice in product(*(tuple(split(x[1])) for x in run)):
                weight, left, right = Q(1), (0, 0), (0, 0)
                for (i, c), x in zip(choice, run):
                    weight *= c
                    left, right = add(left, i), add(right, sub(x[1], i))
                weight *= turn*before*fan_moment(tuple(sum(i) for i, _ in choice),
                                                 tuple(sum(x[1])-sum(i) for (i, _), x in zip(choice, run)))
                for m in range(n+1):
                    a, b = add(left, (n-m, m)), add(right, (m, n-m))
                    v = weight*comb(n, m)*(-1)**m
                    if ghosts:
                        put(out, word[:t]+(((C, a), (C, b))+rest,)+word[t+1:], n, v)
                    else:
                        put(out, word[:t]+(((C, a), (B, b))+rest,)+word[t+1:], n, v)
                        put(out, word[:t]+(((B, a), (C, b))+rest,)+word[t+1:], n, -v)
    return clean(out)


def leading(job):
    lengths, ghosts, derivatives, n = job
    p = random_word(random.Random(f"{job}"), lengths, ghosts, derivatives)
    if not p:
        return 0
    (word, c), = p.items()
    full = {w: {n: v[n]} for w, v in apply(n, p).items() if v.get(n)}
    ok(all(max(v) <= n for v in apply(n, p).values()), "highest power of N")
    ours = {w: {n: v[n]*c[0]} for w, v in planar(n, word).items()}
    return ok(full == ours, f"planar {p} {n}")


# 5. Formulas (4), (5), (7), the table and (9).

def f_su2(a, b, c):
    return 0 if len({a, b, c}) != 3 else 1 if (a-b) % 3 == 2 else -1


def path(colours, d, e):
    """(ad ... ad)_{de} with (ad_a)_{de} = f_{aed}."""
    row = {d: 1}
    for a in colours:
        row = {r: v for r in range(3) if (v := sum(x*f_su2(a, r, s) for s, x in row.items()))}
    return row.get(e, 0)


def component_formulas():
    """Units g^2/(8 pi^2) = 1. The charge is -2 d_n in the letters f, l."""
    done = 0
    for n in (1, 2, 3):
        for colours in product(range(3), repeat=n+1):
            want = {}
            for order in permutations(colours):
                for d, e in product(range(3), repeat=2):
                    v = Q(2*path(order, d, e), factorial(n)**3*(n+1))
                    for m in range(n+1):
                        accumulate(want, (Jet(C, d, (n-m, m)), Jet(B, e, (m, n-m))), v*comb(n, m)*(-1)**m)
            got = {w: -2*v for w, v in fan(n, dict([(tuple(sorted(Jet(B, a, (0, 0)) for a in colours)), Q(1))])).items()}
            done += ok(got == want, f"(4) {colours}")
    for a, b, i in product(range(3), range(3), ((1, 0), (0, 1))):
        want = {}
        for d, e in product(range(3), repeat=2):
            v = Q(path((a, b), d, e), 3)
            for j, k, s in (((1, 0), (0, 1), 1), ((0, 1), (1, 0), -1)):
                accumulate(want, (Jet(C, d, add(i, j)), Jet(C, e, k)), s*v)
                accumulate(want, (Jet(C, d, j), Jet(C, e, add(i, k))), 2*s*v)
        got = {w: -2*v for w, v in fan(1, {(Jet(B, a, (0, 0)), Jet(C, b, i)): Q(1)}).items()}
        done += ok(got == want, f"(5) {a}{b}{i}")
    return done


def expression(*terms):
    """Terms (coefficient, power of N, text)."""
    return total(*({w: {q+p: c*v for q, v in x.items()} for w, x in parse(t).items()} for c, p, t in terms))


W2 = (("tr(f f02 l20)", 1), ("tr(f l20 f02)", -1), ("tr(f f20 l02)", 1), ("tr(f l02 f20)", -1), ("tr(f f11 l11)", -2), ("tr(f l11 f11)", 2))
W3 = (("tr(l30 f03)", 1), ("tr(l21 f12)", -3), ("tr(l12 f21)", 3), ("tr(l03 f30)", -1))


def eps(c, p, pattern):
    """c N^p eps^{ij} pattern, with L for the gaugino with index i and F for f_j."""
    return [(c, p, pattern.replace("L", "l10").replace("F", "f01")), (-c, p, pattern.replace("L", "l01").replace("F", "f10"))]


def table():
    rows = [
        ("tr(l10 l01)", [], [], []),
        ("tr(f l10)", [(2, 1, "tr(l11 l10)"), (2, 1, "tr(l01 l20)")], [], []),
        ("tr(f l01)", [(2, 1, "tr(l02 l10)"), (2, 1, "tr(l01 l11)")], [], []),
        ("tr(f f)", eps(-4, 1, "tr(L F)"), [], []),
        ("tr(f f f)", eps(-3, 1, "tr(f L F)")+eps(-3, 1, "tr(f F L)"), [], []),
        ("tr(f l10 l01)", [(Q(1, 3), 1, "tr(l01 l01 l20)"), (-Q(1, 3), 1, "tr(l02 l10 l10)")], [], []),
        ("tr(f f) tr(f f)",
         eps(-8, 1, "tr(f f) tr(L F)")+eps(8, 0, "tr(f L f F)")+eps(-8, 0, "tr(f L F f)")+eps(-8, 0, "tr(L f f F)")+eps(8, 0, "tr(L f F f)"),
         [(Q(10*s, 3), 1, t) for t, s in W2], [(-Q(5*s, 27), 2, t) for t, s in W3]),
        ("tr(f f f f)",
         eps(-4, 1, "tr(f f L F)")+eps(-4, 1, "tr(f f F L)")+eps(-8, 0, "tr(f f) tr(L F)")+eps(8, 0, "tr(f L) tr(f F)"),
         [(Q(s, 3), 2, t) for t, s in W2]+[(2*s, 0, t) for t, s in W2], [(-Q(s, 54), 3, t) for t, s in W3]+[(-Q(s, 9), 1, t) for t, s in W3]),
    ]
    done = 0
    for text, *loops in rows:
        ok(not physical(0, parse(text)), "tree "+text)
        for n, terms in enumerate(loops, 1):
            done += ok(physical(n, parse(text)) == expression(*terms), f"table {text} {n}")
    f, l1, l2 = (B, (0, 0)), (C, (1, 0)), (C, (0, 1))
    for x, text in (((f,), "f"), ((l1,), "l10"), ((f, l2), "f l01"), ((l1, f, l2), "l10 f l01")):       # (7) with passive letters x
        got = {w: {p: -2*v for p, v in c.items()} for w, c in d(1, (x+(f, f),), True, (len(x), len(x)+1)).items()}
        sign = (-1)**sum(p for p, _ in x)     # the odd charge passes x
        want = eps(-sign, 1, f"tr({text} L F)")+eps(-sign, 1, f"tr({text} F L)")
        want += eps(-2*sign, 0, f"tr({text}) tr(L F)") if len(x) > 1 else []
        done += ok(got == expression(*want), f"(7) {text}")
    # (10): Leibniz at first order, in units g^2/(16 pi^2)
    square, extra = physical(1, parse("tr(f f) tr(f f)")), physical(0, expression((4, 0, "tr(f f10 f01)"), (-4, 0, "tr(f f01 f10)")))
    done += ok(total(square, extra) == expression(*eps(-8, 1, "tr(f f) tr(L F)")), "(10)")
    return done


# 6. The planar proposition: (9) with commuting letters, and the count of single traces.

def commuting(p, power):
    """The part N^power on single traces, with all letters replaced by graded commuting ones."""
    out = {}
    for word, c in p.items():
        if len(word) == 1:
            accumulate(out, tuple(Jet(x[0], 0, x[1]) for x in word[0]), c.get(power, 0))
    return out


def derivative(p, axis):
    out = {}
    for word, c in p.items():
        for i, x in enumerate(word):
            accumulate(out, word[:i]+(x._replace(index=add(x.index, axis)),)+word[i+1:], c)
    return out


def towers():
    b, c1, c2, done = (B, (0, 0)), (C, (1, 0)), (C, (0, 1)), 0

    def flat(*letters):
        out = {}
        accumulate(out, tuple(Jet(x[0], 0, x[1]) for x in letters), Q(1))
        return out
    for n in range(2, 7):
        left = commuting(apply(1, poly((b,)*n), True), 1)
        want = {}
        for own, other, s in ((c1, (0, 1), 1), (c2, (1, 0), -1)):
            for w, v in derivative(flat(*(b,)*(n-1), own), other).items():
                accumulate(want, w, s*v*Q(n, n-1))
        done += ok(left == want, f"(9) A_{n}")
    for n in range(1, 7):
        for own in (c1, c2):
            left = commuting(apply(1, poly((b,)*n+(own,)), True), 1)
            done += ok(left == derivative(flat(*(b,)*(n-1), c1, c2), own[1]) and left, f"(9) B_{n}")
        for order in ((c1, c2), (c2, c1)):
            done += ok(not commuting(apply(1, poly((b,)*n+order), True), 1), f"(9) C_{n}")
    return done


PRIME = 2**31-19


def single_traces(w1, w2):
    """Cyclic words of length at least two and given bidegree, without undifferentiated ghosts, by ghost number."""
    letters = [(p, (a-1+p, b-1+p), (a, b)) for a in range(w1+1) for b in range(w2+1) for p in (B, C) if (a and b if p == B else a+b)]
    out, stack = {}, [((), w1, w2)]
    while stack:
        word, a, b = stack.pop()
        if not a and not b and len(word) > 1:
            got = normal((word,))
            if got:
                out.setdefault(sum(x[0] for x in word), set()).add(got[0])
        stack.extend((word+((p, i),), a-u, b-v) for p, i, (u, v) in letters if u <= a and v <= b)
    return out


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = min(row)
            if k not in pivots:
                inverse = pow(row[k], -1, PRIME)
                pivots[k] = {j: v*inverse % PRIME for j, v in row.items()}
                break
            c = row[k]
            for j, v in pivots[k].items():
                x = (row.get(j, 0)-c*v) % PRIME
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
    return len(pivots)


def planar_count(job):
    """Dimensions of the cohomology of the complete planar charge at coupling one."""
    words = single_traces(*job)
    top, ranks = max(words), {-1: 0}
    index = {w: i for g in words for i, w in enumerate(sorted(words[g]))}
    for g in range(top+1):
        rows = []
        for w in sorted(words.get(g, ())):
            image = {}
            for n in range(min(len(w[0]), 1+sum(x[0] == B for x in w[0]))):
                for u, c in planar(n, w).items():
                    if (C, (0, 0)) not in u[0]:
                        image[index[u]] = image.get(index[u], 0)+c[n]
            rows.append({k: r for k, v in image.items() if (r := v.numerator*pow(v.denominator, -1, PRIME) % PRIME)})
        ranks[g] = rank(rows)
    found = [len(words.get(g, ()))-ranks[g]-ranks[g-1] for g in range(top+1)]
    ok(found == [int(g == 2 and job[0] == job[1]) for g in range(top+1)], f"planar count {job} {found}")
    return 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--large", action="store_true", help="planar count through total weight 10 instead of 8")
    a = ap.parse_args()
    shapes = [(2,), (3,), (4,), (2, 2), (5,), (2, 3), (2, 2, 2)]
    small = [(s, g, r, k) for s in shapes[:4] for g in range(3) if g < sum(s) for r in range(3) for k in range(2)]
    square = [(s, g, r, m) for s in shapes for g in range(3) if g < sum(s) for r in range(3) for m in (1, 2, 3)
              if m <= sum(s) and (sum(s) < 5 or r+m <= 3) and (m < 3 or r < 2)]
    first = [(s, g, r, n) for s in shapes for g in range(3) if g < sum(s) for r in range(3) for n in range(4)
             if n < sum(s) and (n < 3 or r < 2) and g <= sum(s)-n]
    with ProcessPoolExecutor(a.jobs) as pool:
        late = pool.submit(lemma, 4), pool.submit(component_formulas), pool.submit(table), pool.submit(towers)
        print("SU(2) components:", sum(pool.map(against_components, small)))
        print("square of the charge, all N:", sum(pool.map(nilpotent, square)))
        print("planar rule:", sum(pool.map(leading, first)))
        for name, x in zip(("Lemma", "formulas (4), (5)", "table, (7), (10)", "(9)"), late):
            print(f"{name}:", x.result())
        top = 10 if a.large else 8
        weights = [(u, t-u) for t in range(top, 1, -1) for u in range(t-1, 0, -1) if u >= t-u]
        print("planar count, bidegrees:", sum(pool.map(planar_count, weights)))
    print("PASS")


if __name__ == "__main__":
    main()
