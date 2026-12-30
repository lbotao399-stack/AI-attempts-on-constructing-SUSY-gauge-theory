"""The input of Propositions K and N: single-trace cohomology before trace relations, computed directly from cyclic words.

    python3 -I -B check_stable.py --jobs 16         # seconds

For every number n of letters, number e of letters b and weight p^u q^v in the range:
1. The cohomology of the tree charge on cyclic words has the dimension of the forms of degree n-1 on C^{2|1} modulo exact ones.
2. All of it is seen when the letters are replaced by commuting ones (1x1 matrices).
3. Under transposition, reversal with a sign for every letter, the cohomology has the sign (-1)^n. So for antisymmetric and symplectic matrices exactly the traces with
   an even number of letters remain.
Ranks modulo 2^31-1. The letters are those of the relative complex, without the undifferentiated ghost.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor

P = 2**31-1


def words(n, e, u, v):
    """All words of n letters, e of them b. A letter is (k, i, j): k = 0 ghost, weight (i, j) != 0; k = 1 letter b, weight (i+1, j+1)."""
    if n == 0:
        if (e, u, v) == (0, 0, 0):
            yield ()
        return
    if u < e or v < e or u+v < n+e:
        return
    for k in (0, 1):
        if k > e or n-1 < e-k:
            continue
        for i in range(u-k+1):
            for j in range(v-k+1):
                if k or i+j:
                    for rest in words(n-1, e-k, u-i-k, v-j-k):
                        yield ((k, i, j),)+rest


def odd(w):
    return sum(x[0] == 0 for x in w) & 1


def canonical(w):
    """Representative under rotation and its sign; sign 0 if the cyclic word vanishes."""
    best, sign, zero = w, 1, False
    for r in range(1, len(w)):
        a, b = w[:r], w[r:]
        s = -1 if odd(a) and odd(b) else 1
        x = b+a
        if x < best:
            best, sign = x, s
        if x == w and s < 0:
            zero = True
    return best, 0 if zero else sign


def differential(w):
    """c -> -cc, b -> bc-cb, without the terms that contain the undifferentiated ghost."""
    out, before = {}, 1
    for p, (k, m, n) in enumerate(w):
        for i in range(m+1):
            for j in range(n+1):
                a, c = (0, i, j), (k, m-i, n-j)
                if not i+j or (not k and c[1]+c[2] == 0):
                    continue
                for pair, sign in (((a, c), -1),)+((((c, a), 1),) if k else ()):
                    x, s = canonical(w[:p]+pair+w[p+1:])
                    if s:
                        out[x] = out.get(x, 0)+before*sign*s
        if not k:
            before = -before
    return out


def commuting(w):
    """The word in supercommuting letters."""
    ghosts = [x for x in w if x[0] == 0]
    if len(set(ghosts)) < len(ghosts):
        return {}
    sign = (-1)**sum(ghosts[i] > ghosts[j] for j in range(len(ghosts)) for i in range(j))
    return {tuple(sorted(w)): sign}


def transpose(w):
    """Trace of the reversed word with a sign for every letter: the same trace for antisymmetric or symplectic matrices."""
    g = sum(x[0] == 0 for x in w)
    x, s = canonical(w[::-1])
    return x, s*(-1)**(g*(g-1)//2+len(w))


def eliminate(rows):
    """Row reduction of sparse rows (vector, companion); returns the rank and the companions of the zero rows."""
    pivots, kernel = {}, []
    for row, tag in rows:
        row, tag = dict(row), dict(tag)
        while row:
            k = min(row)
            if k not in pivots:
                f = pow(row[k], P-2, P)
                pivots[k] = {a: c*f % P for a, c in row.items()}, {a: c*f % P for a, c in tag.items()}
                break
            f = row[k]
            for target, source in zip((row, tag), pivots[k]):
                for a, c in source.items():
                    t = (target.get(a, 0)-f*c) % P
                    if t:
                        target[a] = t
                    else:
                        target.pop(a, None)
        else:
            kernel.append(tag)
    return len(pivots), kernel


def basis(n, e, u, v):
    return sorted({x for x, s in map(canonical, words(n, e, u, v)) if s})


def image(vector, rule):
    out = {}
    for w, c in vector.items():
        for x, d in rule(w).items():
            t = (out.get(x, 0)+c*d) % P
            if t:
                out[x] = t
            else:
                out.pop(x, None)
    return out


def forms(p, e, u, v):
    """Number of forms of degree p on C^{2|1} with e factors eps or d(eps), of weight (u, v); eps has weight (1, 1)."""
    if p < 0:
        return 0
    total = 0
    for eps in (0, 1):
        k = e-eps                                # powers of d(eps)
        for x in (0, 1):
            for y in (0, 1):
                total += k >= 0 and k+x+y == p and u-e-x >= 0 and v-e-y >= 0
    return total


def case(task):
    n, e, u, v = task
    here = basis(n, e, u, v)
    rank, kernel = eliminate([({x: c % P for x, c in differential(w).items() if c % P}, {w: 1}) for w in here])
    below = [{x: c % P for x, c in differential(w).items() if c % P} for w in basis(n-1, e, u, v)] if n > 1 else []
    exact, _ = eliminate([(r, {}) for r in below])
    dimension = len(kernel)-exact
    seen, _ = eliminate([(image(z, commuting), {}) for z in kernel])
    # z - (-1)^n transpose(z) must be exact
    def rule(w):
        x, s = transpose(w)
        return {x: s} if s else {}

    both = [(r, {}) for r in below]
    for z in kernel:
        d = dict(z)
        for x, c in image(z, rule).items():
            d[x] = (d.get(x, 0)-(-1)**n*c) % P
        both.append(({x: c for x, c in d.items() if c}, {}))
    even, _ = eliminate(both)
    wanted = sum((-1)**j*forms(n-1-j, e, u, v) for j in range(n))
    return task, dimension, seen, wanted, even == exact


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--total", type=int, default=10, help="largest u+v")
    a = parser.parse_args()
    tasks = [(n, e, u, t-u) for t in range(1, a.total+1) for u in range((t+1)//2, t+1) for n in range(1, t+1) for e in range(min(n, t-u)+1)
             if n+e <= t]
    good, classes = True, 0
    with ProcessPoolExecutor(a.jobs) as pool:
        for task, dimension, seen, wanted, reversal in pool.map(case, sorted(tasks, key=lambda t: -t[2]-t[3])):
            classes += dimension
            if not (dimension == seen == wanted and reversal):
                good = False
                print("FAIL (letters, b, u, v)", task, "cohomology", dimension, "seen", seen, "forms", wanted, "transposition", reversal)
    print("PASS" if good else "FAIL", f"{len(tasks)} places with u+v <= {a.total}, {classes} single-trace classes: dimension of the forms, "
          "all seen for commuting letters, sign (-1)^n under transposition")
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
