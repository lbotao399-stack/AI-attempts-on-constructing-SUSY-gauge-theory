"""Check the generator change on both variables before Hermiticity is available."""
from itertools import product
from random import Random


def require(t, why):
    if not t:
        raise SystemExit("FAIL " + why)


def star(x):
    return x.conjugate()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def evaluate(word, tests):
    # Each column gives one linear probe of the tensor of the letters.
    out = []
    for directions in tests:
        u = 1
        for v, r in zip(word, directions):
            u *= dot(v, r)
        out.append(u)
    return out


def kernel(u, v, n):
    # Non-Hermitian at each finite n. A positive leading term and a small
    # off-diagonal remainder after division by n.
    return n*sum(star(a)*b for a, b in zip(u, v)) + (1+1j)*star(u[0])*v[1]


def expand(word):
    ans = {}
    for j in product(range(3), repeat=len(word)):
        coeff = 1
        for v, a in zip(word, j):
            coeff *= v[a]
        if coeff:
            ans[j] = coeff
    return ans


def main():
    rng = Random(771391)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    choices = (1, -1, 1j, -1j, 0)

    def vec():
        return tuple(rng.choice(choices) for _ in range(3))

    pairs = wrong = defects = words = 0
    for _ in range(7):
        tests = [[vec() for _ in range(3)] for _ in range(5)]
        probes = {j: evaluate([basis[a] for a in j], tests)
                  for k in range(4) for j in product(range(3), repeat=k)}
        v = vec()
        family = [(), (v, v)] + [
            tuple(vec() for _ in range(k)) for k in range(1, 4) for _ in range(4)]
        vectors = [evaluate(w, tests) for w in family]
        expansions = [expand(w) for w in family]
        words += len(family)
        for n in (1, 4, 19, 73):
            k = {(i, j): kernel(u, v, n) for i, u in probes.items() for j, v in probes.items()}
            for x, cx in enumerate(expansions):
                for y, cy in enumerate(expansions):
                    a = kernel(vectors[x], vectors[y], n)
                    b = sum(star(c)*d*k[i, j] for i, c in cx.items() for j, d in cy.items())
                    bad = sum(c*d*k[i, j] for i, c in cx.items() for j, d in cy.items())
                    require(a == b, "two-variable row reconstruction")
                    wrong += bad != a
                    defects += a != star(kernel(vectors[y], vectors[x], n))
                    pairs += 1
            u = [rng.choice(choices) for _ in family]
            w = {j: sum(c*cs.get(j, 0) for c, cs in zip(u, expansions)) for j in probes}
            before = sum(star(c)*d*kernel(x, y, n) for c, x in zip(u, vectors)
                         for d, y in zip(u, vectors))
            after = sum(star(c)*d*k[i, j] for i, c in w.items() for j, d in w.items())
            require(before == after, "quadratic form")
    # A projection onto columns alone cannot justify the other argument.
    # The first column spans the second, but row 2 differs from row 1.
    m = ((0, 0), (-1, -1))
    require(all(r[0] == r[1] for r in m) and m[0][0] == 0 and m[1][1] < 0, "one-sided trap")
    require(wrong > 900 and defects > 800, "controls")
    print(f"PASS {words} words, {pairs} pairs, {wrong} incorrect left coefficients, "
          f"{defects} non-Hermitian inputs detected")


if __name__ == "__main__":
    main()
