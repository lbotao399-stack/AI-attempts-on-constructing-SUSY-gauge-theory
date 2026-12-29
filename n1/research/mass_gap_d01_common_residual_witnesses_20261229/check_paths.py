"""Exhaustive small path dependencies and signed first-visit partitions."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from random import Random


def insist(ok, why):
    if not ok:
        raise ValueError(why)


def mask_tests():
    """Sum directly without locating, cutting or estimating any cycles."""
    rnd = Random(120935)
    count = 0
    cyclic = 0
    for n in range(1, 6):
        for downstream in product(*[[j for j in range(-1, n) if j != i] for i in range(n)]):
            # Heterogeneous boxes. The parent takes a position in its own box.
            sizes = [rnd.randrange(1, 4) for _ in range(n)]
            indices = [range(size) for size in sizes]
            masks = []
            weights = []
            budget = 1
            for i, target in enumerate(downstream):
                w = [rnd.randrange(-4, 5) for _ in indices[i]]
                weights.append(w)
                cols = indices[target] if target >= 0 else [0]
                columns = [[rnd.randrange(2) for _ in indices[i]] for _ in cols]
                masks.append(columns)
                budget *= max(map(sum, columns))*sum(x*x for x in w)
            signed = absolute = 0
            for x in product(*indices):
                if all(masks[i][x[d] if d >= 0 else 0][x[i]]
                       for i, d in enumerate(downstream)):
                    term = prod(weights[i][k] for i, k in enumerate(x))
                    signed += term
                    absolute += abs(term)
            insist(signed*signed <= absolute*absolute <= budget,
                   (n, downstream, signed, absolute, budget))
            cyclic += int(-1 not in downstream)
            count += 1
    insist(count == 3413 and cyclic == 1114, (count, cyclic))
    return count, cyclic


def rectangles():
    """Compute each restricted sum by independent one-variable sums."""
    count = words = empty = 0
    alphabet = range(5)
    for centers in range(4):
        for n in range(6):
            balls = [{0, 1}, {2}, {3, 4}][:centers]
            rows = [[Q((-1)**(k+i)*(2*i+3*k+1), 2+i+k) for k in alphabet]
                    for i in range(n)]
            direct = {}
            for x in product(alphabet, repeat=n):
                words += 1
                selection = tuple(next((i for i in range(n) if x[i] in ball), n)
                                  for ball in balls)
                if n in selection:
                    continue
                insist(len(set(selection)) == len(selection), (n, x, selection))
                direct[selection] = direct.get(selection, 0) + prod(
                    rows[i][k] for i, k in enumerate(x))
            for a in permutations(range(n), centers):
                factored = prod(sum(rows[i][k] for k in alphabet if all(
                    (a[j] != i or k in ball) and (a[j] <= i or k not in ball)
                    for j, ball in enumerate(balls))) for i in range(n))
                insist(factored == direct.pop(a, 0), (n, a, factored))
                count += 1
                empty += int(factored == 0)
            insist(not direct, (n, centers, direct))
    insist(count == 151 and words == 15624 and empty > 0, (count, words, empty))
    return count, words, empty


if __name__ == "__main__":
    print("PASS endpoint masks and rootless cases", mask_tests(),
          "rectangles, position words, zeros", rectangles())
