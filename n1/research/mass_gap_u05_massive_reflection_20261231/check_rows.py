"""Exact two-sided row reduction without Hermiticity.

Use small Gaussian integers. Check both row functionals on a spanning
basis, the mixed forms and the reduced quadratic in each cutoff. Include
a one-sided counterexample with every entry equal to zero or one.
"""
from random import Random


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL " + message)


def main():
    rng = Random(53731)
    def gaussian():
        return complex(rng.randrange(-2, 3), rng.randrange(-2, 3))

    def dot(v, w):
        return sum((x.conjugate()*y for x, y in zip(v, w, strict=True)), 0j)

    def action(h, v):
        return [sum((x*y for x, y in zip(row, v, strict=True)), 0j) for row in h]

    def adjoint(h):
        return [[x.conjugate() for x in col] for col in zip(*h, strict=True)]

    def mixed(h, u, v):
        return dot(u, action(h, v))

    def synthesize(words, coefficients, d):
        return [sum((c*w[j] for c, w in zip(coefficients, words, strict=True)), 0j)
                for j in range(d)]

    def rows(h, v):
        return action(h, v), action(adjoint(h), v)

    def measured(h, words):
        return [[mixed(h, u, v) for v in words] for u in words]

    def basis(d):
        return [[complex(i == j) for i in range(d)] for j in range(d)]

    trials = nonreal = singular = wrong = 0
    for d in range(1, 6):
        unit = basis(d)
        for n in range(8):
            for _ in range(8):
                words = [[gaussian() for _ in range(d)] for _ in range(n)]
                if n >= 3:
                    words[-1] = words[0][:]
                a = [gaussian() for _ in words]
                b = synthesize(words, a, d)
                # One fixed coefficient vector b shared by all cutoffs.
                for cutoff in range(6):
                    h = [[gaussian() for _ in range(d)] for _ in range(d)]
                    if cutoff == 0:
                        h[0] = [0j]*d
                        singular += 1
                    if cutoff == 1:
                        h = [[0j]*d for _ in range(d)]
                        singular += 1
                    right, left = rows(h, b)
                    for j, u in enumerate(unit):
                        require(right[j] == sum((c*mixed(h, u, v)
                                for c, v in zip(a, words, strict=True)), 0j), "first rows")
                        require(left[j] == sum((c*mixed(h, v, u).conjugate()
                                for c, v in zip(a, words, strict=True)), 0j), "second rows")
                    x = mixed(measured(h, words), a, a)
                    require(x == mixed(h, b, b), "paired row reduction")
                    nonreal += x.imag != 0
                    wrong += x != mixed(h, [t.conjugate() for t in b], b)
                    require(abs(x) < 2**28, "integer safety")
                    trials += 1
    # Y and X have identical first rows for all probes, distinct second
    # rows and different quadratic values. A single column test can fail.
    h = [[1, 0], [1, 0]]
    x, y = [1, 0], [1, 1]
    require(rows(h, x)[0] == rows(h, y)[0], "one-sided fixture")
    require(rows(h, x)[1] != rows(h, y)[1], "two-sided separator")
    require((mixed(h, x, x), mixed(h, y, y)) == (1, 2), "one-sided failure")
    require(nonreal > 400 and wrong > 400, "insensitive family")
    print(f"PASS {trials} exact reductions, {singular} singular, {nonreal} nonreal, "
          f"{wrong} conjugation failures detected, one-sided 1 vs 2")


if __name__ == "__main__":
    main()
