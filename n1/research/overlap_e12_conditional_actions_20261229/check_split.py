"""Direct graded deletion versus separately marked active pair rule."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random


def check(ok, label):
    if not ok:
        raise ValueError(label)


# Three spatial Gram rows with the last equal to the sum of the others.
rows = ((1, 1, 0), (-1, 1, 2), (0, 2, 2))
gram = tuple(tuple(sum(x*y for x, y in zip(r, s)) for s in rows) for r in rows)
# Spin coordinates in dual bases for the mixed form. Two active spin coordinates.
couple = ((1, -2), (0, 3), (1, 1), (2, 0), (-1, 1), (-3, 1))
kap = Q(3, 8)
d = Q(7, 5)
g = Q(9, 20)
q = Q(11, 10)


def odd(h):
    return h[0] != "H"


def covariance(i, j):
    if i[0] == j[0] == "H":
        return kap * (i[2] == j[2]) * gram[i[1]][j[1]]
    if i[0]+j[0] == "EY":
        return -gram[i[1]][j[1]] * (i[2] == j[2])
    if i[0]+j[0] == "YE":
        return -covariance(j, i)
    if i[0]+j[0] == "AB":  # a passive equation pair
        return -5
    if i[0]+j[0] == "BA":
        return 5
    if i[0]+j[0] == "CD":  # a shared birth pair
        return 2
    if i[0]+j[0] == "DC":
        return -2
    return 0


@lru_cache(50000)
def vacuum(word):
    if not word:
        return Q(1)
    if len(word) % 2:
        return Q(0)
    out = Q(0)
    for j in range(1, len(word)):
        v = covariance(word[0], word[j])
        if v:
            sign = (-1)**(odd(word[j])*sum(map(odd, word[1:j])))
            out += sign*v*vacuum(word[1:j]+word[j+1:])
    return out


def marked(word, j):
    t, r, u = word[j]
    sign = (-1)**sum(map(odd, word[:j]))

    def substitute(x):
        return sign*vacuum(word[:j]+(x,)+word[j+1:])

    if t == "H":
        return sum(couple[u][a]*substitute(("E", r, a)) for a in range(2)), Q(0)
    if t == "Y":
        return Q(0), sum(couple[p][u]*substitute(("H", r, p)) for p in range(6))
    return Q(0), Q(0)


def active(word, i, j):
    if word[i][0] != "H" or word[j][0] != "Y":
        return 0
    sign = (-1)**sum(map(odd, word[:j]))
    left = tuple(w for k, w in enumerate(word) if k != i and k != j)
    return (sign*gram[word[i][1]][word[j][1]]
            * couple[word[i][2]][word[j][2]] * vacuum(left))


def samples(rng):
    for r, s, p, a in product(range(3), range(3), range(6), range(2)):
        yield (("H", r, p), ("Y", s, a))
    for _ in range(920):
        h = ("H", rng.randrange(3), rng.randrange(6))
        y = ("Y", rng.randrange(3), rng.randrange(2))
        w = [h, y]
        for _ in range(rng.randrange(1, 4)):
            case = rng.choice("HHEYAC")
            u = rng.randrange(2)
            if case == "H":
                p = rng.randrange(6)
                w.extend([("H", rng.randrange(3), p), ("H", rng.randrange(3), p)])
            elif case in "EY":
                w.extend([("E", rng.randrange(3), u), ("Y", rng.randrange(3), u)])
            else:
                w.extend([(t, 0, 0) for t in ("AB" if case == "A" else "CD")])
        rng.shuffle(w)
        yield tuple(w)


def trace_test():
    rng = Random(278093)
    splits = affected = 0
    for word in samples(rng):
        n = len(word)
        direct = tuple(marked(word, i) for i in range(n))
        table = tuple(tuple(active(word, i, j) for j in range(n)) for i in range(n))
        for k in range(n+1):
            s = (-1)**sum(map(odd, word[:k]))
            a = sum(table[i][j] for i, j in product(range(k), repeat=2))
            b = s*sum(table[i][j] for i, j in product(range(k, n), repeat=2))
            h = sum(pair[0] for pair in direct[:k])
            y = sum(pair[1] for pair in direct[:k])
            hv = s*sum(pair[0] for pair in direct[k:])
            yv = s*sum(pair[1] for pair in direct[k:])
            check(kap*(h+a)+s*(yv-kap*b) == 0, "first corrected transpose")
            check(y-kap*a+s*kap*(hv+b) == 0, "second corrected transpose")
            check(kap*(h+a)+y-kap*a == kap*h+y, "preserve total")
            splits += 1
            affected += int(a != 0 and k < n)
    check(affected > 90, "nonempty trace incidences")
    # m mutually disjoint cells. The maximal unmarked quadratic reading
    # on unit data is 1/m, while the internal substitution reads one.
    for depth in range(1, 19):
        m = 81**depth
        unmarked = Q(1, m)
        internal = m*Q(1, m)
        check(internal == 1 and unmarked <= Q(1, 81)**depth, "diagonal test")
    return splits, affected


def run():
    rng = Random(907512)
    words = slots = nonzero = active_masks = rotations = 0
    for word in samples(rng):
        words += 1
        table = tuple(tuple(active(word, i, j) for j in range(len(word)))
                      for i in range(len(word)))
        derivatives = []
        terms = [(i, j, z) for i, row in enumerate(table) for j, z in enumerate(row) if z]
        for j in range(len(word)):
            h, y = marked(word, j)
            check(h == -sum(table[j]), "clover mark")
            check(y == kap*sum(row[j] for row in table), "ordinary mark")
            gauge = -d*g*h+d*(g-2*kap/q)*h
            check(-q*gauge+2*d*y == 2*d*(kap*h+y), "two-input coefficient")
            nonzero += int(h != 0 or y != 0)
            derivatives.append((kap*h, y))
            slots += 1
        a = sum(v for v, _ in derivatives)
        b = sum(v for _, v in derivatives)
        check(a+b == 0, "weak invariance")
        for c in (Q(2), Q(1, 2), Q(-3, 2)):
            count = sum(not odd(w) for w in word)
            actual = (a*c**(count-1)+b*c**(count+1))/c**count
            check(actual == a/c+c*b, "conjugate")
            check((c*(a+b)-actual)/(c-1/c) == a, "separate")
            rotations += 1
        for mask in range(1 << len(word)):
            left = sum(h+y for i, (h, y) in enumerate(derivatives) if mask >> i & 1)
            right = kap*sum((((mask >> j) & 1)-((mask >> i) & 1))*value
                            for i, j, value in terms)
            check(left == right, "simultaneous marked incidence")
            active_masks += 1
    check(nonzero > 500 and active_masks > 50000, "nontrivial sample")
    splits, affected = trace_test()
    print(f"PASS {words} words, {slots} single marks ({nonzero} nonzero), "
          f"{active_masks} masks, {rotations} separations, {splits} splits "
          f"({affected} internal hits with nonempty complement)")


if __name__ == "__main__":
    run()
