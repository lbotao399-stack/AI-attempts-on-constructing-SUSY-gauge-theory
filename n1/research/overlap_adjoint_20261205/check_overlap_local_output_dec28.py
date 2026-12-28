"""Finite tests of the ordered local output estimate. No uniform bounds."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(key, claim):
    if not claim:
        raise AssertionError(key)
    COUNTS[key] += 1


def blob(file):
    data = file.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    proof = HERE / "overlap_local_output_dec28.md"
    review = HERE / "local_output_review_dec28.md"
    check("proof", blob(proof) == "ea9c8694dc398bed5c51e71ee6aa00da617b714b")
    check("review", blob(review) == "2630d5098b0c64133dc9c0c52c1a3ef5f97b6def")
    for f in (proof, review):
        for path in re.findall(r"\]\(([\w./-]+\.md)\)", f.read_text()):
            check("link", (HERE / path).is_file())
    pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", proof.read_text())
    check("coverage", len(pins) == len(set(pins)) == 19)
    for path, h in pins:
        check("input", blob(HERE / path) == h)


def powers():
    first = Q(1, 2) - Q(7, 5)
    adj = Q(3, 2) - Q(4, 5)
    check("local hits", adj - Q(3, 5) == Q(1, 10) > Q(1, 11))
    check("selected", first == -Q(9, 10))
    check("interpolation", first*5 + Q(1, 2) == -4)
    check("gain", Q(4, 5)/6 == Q(2, 15))
    check("near group", 4*Q(1, 20) > Q(2, 15))
    check("stopped", Q(4, 5) - Q(3, 2)/10 == Q(13, 20) > Q(2, 15))
    for j, p, extra in product(range(8), repeat=3):
        check("columns and roots", 4*extra - Q(3, 2)*extra
              - Q(5, 2)*(j+extra) - Q(3, 2)*p + Q(3, 2)*p == -Q(5, 2)*j)
    for n in range(1, 33):
        for offset in range(6):
            # Counts proportional to perfect sixth powers.
            w = [((i+offset)*7 % 13) for i in range(n)]
            check("Holder", sum(x**5 for x in w)**6 <= n*sum(x**6 for x in w)**5)
            for ratio in (1, 3, 5):
                # Clear all fractional powers in the two-price bound.
                m, s, M = n, n*ratio, n*ratio*5
                for E in (0, 1, 17, M**4):
                    fixed = (Q(E, M**4)**10)/s**9
                    summed = Q(s**5, M**8)
                    check("sixth power to tenth", fixed**5 * summed ==
                          Q(E, M**4)**50 / (s**40 * M**8))
                check("descendant scale", Q(m, s)**4 <= 1)


def hierarchy(dim, base, levels):
    side = base * 3**levels
    sites = tuple(product(range(side), repeat=dim))

    def ancestor(x, r):
        width = 3**(levels-r)
        return tuple((i+width//2)//width % (base*3**r) for i in x)

    def near(u, w, r):
        length = base*3**r
        return max(min((i-j) % length, (j-i) % length) for i, j in zip(u, w)) <= 1

    all_anc = {x: tuple(ancestor(x, r) for r in range(levels+1)) for x in sites}
    sizes = {r: Counter(a[r] for a in all_anc.values()) for r in range(levels+1)}
    fixed = sites[1], sites[len(sites)//2], sites[-1]
    support = [x for x in sites if sum(x) % 5 != 2]
    first_sites = defaultdict(set)
    visited = Counter()
    direct = Counter()
    support_set = set(support)
    for v in sites:
        moving = (v, tuple((i+1) % side for i in v))
        windows = tuple(zip(*(all_anc[x] for x in fixed+moving)))
        seen = Counter()
        for x in sites:
            path = all_anc[x]
            ok = tuple(all(not near(u, w, r) for w in windows[r])
                       for r, u in enumerate(path))
            check("centered persistence", ok == tuple(sorted(ok)))
            r = ok.index(True) if any(ok) else levels
            designation = r, path[r], not any(ok)
            first_sites[designation].add(v)
            seen[designation] += 1
            if x in support_set:
                direct[designation] += (1+v[0])*(-1)**sum(x)*(2+x[-1])
        for (r, u, last), count in seen.items():
            check("whole subtree", count == sizes[r][u])
            visited[r, last] += 1
        for r in range(1, levels+1):
            # A late first site has a parent in the union of excluded balls.
            check("first count", sum(k == r and not last for k, _, last in seen)
                  <= len(windows[r-1])*3**(2*dim))
        check("never count", sum(last for _, _, last in seen)
              <= len(windows[-1])*3**dim)
    for r in range(levels+1):
        for last in (False, True):
            rows = {u: E for (q, u, f), E in first_sites.items() if (q, f) == (r, last)}
            check("site count", len(rows) <= (base*3**r)**dim)
            check("double count", sum(map(len, rows.values())) == visited[r, last])
            for u, E in rows.items():
                # Fix the ancestor, then sum a masked physical profile over
                # descendants. Test the deterministic restriction on v.
                roots = [x for x in support if all_anc[x][r] == u]
                profile = sum((-1)**sum(x)*(2+x[-1]) for x in roots)
                left = direct[r, u, last]
                right = sum(1+v[0] for v in E)*profile
                check("restricted profile", left == right)
    check("nonvacuity", visited[0, False] and visited[levels, False] and visited[levels, True])


def inspections():
    for n in range(1, 8):
        for first in range(n+1):
            for flags in product((0, 1), repeat=n):
                release = [s for s in range(first, n) if all(flags[first:s]) and not flags[s]]
                if all(flags[first:]):
                    release.append(n)
                check("first success", len(release) == 1)
        intervals = [(r, s) for s in range(n+1) for r in range(s+1)]
        for spans in product(intervals, repeat=3):
            # One payment per failed level suffices even for coincident failures.
            active = Counter(k for r, s in spans for k in range(r, s))
            omitted = {s for r, s in spans if s < n} & set(active)
            check("one demand", sum(active.values()) <=
                  3*(len(set(active)-omitted)+len(omitted)) and len(omitted) <= 3)


def exterior():
    def mul(i, j):
        if i & j:
            return 0
        return (-1)**sum((j & ((1 << k)-1)).bit_count()
                         for k in range(i.bit_length()) if (i >> k) & 1)

    for w in range(64):
        for i, j in product((1 << k for k in range(6)), repeat=2):
            # f then f' on the ket act by right multiplication in this order.
            check("adjoint order", mul(w, i)*mul(w | i, j) == mul(i, j)*mul(i | j, w))
            check("reversal", mul(w, j)*mul(w | j, i) == -mul(i, j)*mul(i | j, w))
    # Local labels may be absent, assigned, or outside the partial sum.
    # 0 absent, 1 equation, 2 ordinary, 3 centered, 4 isolated local.
    for word in product(range(5), repeat=5):
        old = all(x == 0 for x in word)
        added = all(x <= 2 for x in word) and any(x in (1, 2) for x in word)
        check("partition", old + added == int(not set(word).intersection((3, 4))))
        if added:
            check("ordinary price", sum(3 if x == 1 else 5 for x in word if x)
                  == 3*sum(bool(x) for x in word)+2*word.count(2))


if __name__ == "__main__":
    sources()
    powers()
    hierarchy(1, 9, 3)
    hierarchy(2, 5, 1)
    inspections()
    exterior()
    for key, count in sorted(COUNTS.items()):
        print(key, count)
    print("PASS", sum(COUNTS.values()), "finite checks")
