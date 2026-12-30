"""Exercise the minor bounds at random, rank-deficient, near-coincident and sharp cases."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from functools import cache
from itertools import combinations
import numpy as np


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def read(matrix):
    n = len(matrix)
    skew = (matrix - matrix.T) / 2

    @cache
    def pf(ids):
        if not ids:
            return 1
        return sum((-1) ** (r + 1) * skew[ids[0], ids[r]] * pf(ids[1:r] + ids[r+1:])
                   for r in range(1, len(ids)))

    def value(word):
        if len(set(word)) < len(word):
            return 0
        m = sum(x > y for j, x in enumerate(word) for y in word[j+1:])
        m += sum(j - k for k, j in enumerate(sorted(word)))
        return (-1) ** m * pf(tuple(j for j in range(n) if j not in word))

    require(abs(value(()) ** 2 - np.linalg.det(skew)) < 1e-11, "Pfaffian orientation")
    return value


def check(a, b, words):
    ua, ub = read(a), read(b)
    delta = np.linalg.norm(a - b, 2)
    for w in words:
        x, y = ua(w), ub(w)
        pairs = max(0, len(a) - len(w)) // 2
        require(max(abs(x), abs(y)) <= 1 + 1e-10, ("unit bound", w))
        require(abs(x - y) <= delta * pairs + 1e-10, ("sensitivity", w, pairs, delta))


def run():
    rng = np.random.default_rng(811244)
    count = 0
    saturated = 0
    for n in range(1, 11):
        words = [w for k in range(n + 1) for w in combinations(range(n), k)]
        words += [w[::-1] for w in words if len(w) >= 2]
        words += [(j, j, j) for j in range(n)] + [tuple(range(n)) + (0,)]

        def random_matrix():
            raw = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            return raw / np.linalg.norm(raw, 2)

        for _ in range(3):
            a, b = random_matrix(), random_matrix()
            ab = (1 - 1e-8) * a + 1e-8 * b
            singular = a.copy()
            singular[0, :] = 0
            singular[:, 0] = 0
            for p, q in [(a, b), (a, ab), (singular, b), (0 * b, singular)]:
                check(p, q, words)
                count += len(words)

        if n % 2:
            continue
        j = np.kron(np.eye(n // 2), [[0., 1.], [-1., 0.]])
        b = np.exp(1e-5j) * j
        check(j, b, words)
        count += len(words)
        f, g = read(j), read(b)
        for k in range(0, n, 2):
            slots = tuple(range(k))
            price = (n - k) // 2
            ratio = abs(f(slots) - g(slots)) / np.linalg.norm(j - b, 2)
            require(abs(f(slots)) == 1 and abs(ratio - price) < 1e-8, "sharpness")
            saturated += 1
    print(f"PASS {count} word comparisons, dimensions 1 to 10, "
          f"{saturated} sharp pair-count cases")


if __name__ == "__main__":
    run()
