"""Exact twisted cyclicity by exterior algebra, retaining incomplete monomials."""
from functools import lru_cache
from itertools import combinations, product
from random import Random


def sign(w):
    if len(w) != len(set(w)):
        return 0
    return (-1)**sum(x > y for i, x in enumerate(w) for y in w[i+1:])


def evaluator(n):
    rng = Random(2089+n)
    a = {(i, j): rng.randrange(-7, 8) for i, j in combinations(range(n), 2)}

    @lru_cache(None)
    def exponential(w):
        if not w:
            return 1
        x, *rest = w
        return sum((-1)**j*a[x, y]*exponential(tuple(rest[:j]+rest[j+1:]))
                   for j, y in enumerate(rest))

    def top(w):
        missing = tuple(x for x in range(n) if x not in w)
        return sign(w+missing)*exponential(missing)

    return top


def main():
    trials = untwisted = repeated = 0
    for n in (2, 4, 6, 8, 10):
        top = evaluator(n)
        # Partition the slots into the two words and the remaining quadratic density.
        for split in product(range(3), repeat=n):
            x = tuple(j for j in range(n) if split[j] == 0)
            y = tuple(j for j in reversed(range(n)) if split[j] == 1)
            a, b = top(x+y), top(y+x)
            if (-1)**len(y)*a != b or (-1)**len(x)*a != b:
                raise SystemExit(f"FAIL swap in rank {n} at {split}")
            trials += 1
            untwisted += int(a != b)
            if x and y:
                if top(x+y+x[:1]) or top(y+x+y[:1]):
                    raise SystemExit("FAIL repeated generator")
                repeated += 2
        # Check a sum with mixed parity in both arguments separately.
        rng = Random(n+114)
        x = [(rng.randrange(-6, 7), tuple(rng.choices(range(n), k=rng.randrange(n+1))))
             for _ in range(45)]
        y = [(rng.randrange(-6, 7), tuple(rng.sample(range(n), rng.randrange(n+1))))
             for _ in range(51)]
        left = sum(a*b*(-1)**len(v)*top(u+v) for a, u in x for b, v in y)
        right = sum(b*a*top(v+u) for b, v in y for a, u in x)
        if left != right:
            raise SystemExit("FAIL linear combinations")
    if not untwisted or evaluator(3)((0, 1, 2)) == -evaluator(3)((2, 0, 1)):
        raise SystemExit("FAIL missing twist or odd-dimensional control")
    print(f"PASS {trials} exact splits, {repeated} repeats, "
          f"{untwisted} noncyclic controls and odd rank control")


if __name__ == "__main__":
    main()
