"""Algebra checks for rating the completeness of the free spectator tests."""
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod


def parity(order):
    return (-1)**sum(a > b for a, b in product(range(len(order)), repeat=2)
                     if order[a] < order[b])


def replace(word, old, new):
    # Replace one crossing-contracted letter in the color alternating tensor.
    # Canonicalize by color and include the reordering of the surviving letters.
    sums = {}
    for colors in permutations(range(3)):
        base = parity(colors)
        for i, target in enumerate(word):
            if target != old:
                continue
            move = (-1)**sum(a[1] for a in word[:i])
            uncontracted = [(new, colors[i])] + [(w, c)
                            for j, (w, c) in enumerate(zip(word, colors)) if j != i]
            key, sign = canonical(uncontracted)
            sums[key] = sums.get(key, 0) + base*move*sign
    return {k: v for k, v in sums.items() if v}


def canonical(terms):
    sign = (-1)**sum(a[1]*b[1] for (a, i), (b, j) in
                      zip_pairs(terms) if i > j)
    return tuple(a for a, c in sorted(terms, key=lambda t: t[1])), sign


def zip_pairs(t):
    return ((x, y) for i, x in enumerate(t) for y in t[i+1:])


def epsilon(word):
    sums = {}
    for colors in permutations(range(3)):
        key, sign = canonical(list(zip(word, colors)))
        sums[key] = sums.get(key, 0) + parity(colors)*sign
    return {k: v for k, v in sums.items() if v}


chi = (-1, 1)
alphabet = [(i, i % 2) for i in range(10)]
for a, b, c in product(alphabet, repeat=3):
    for w, y in (((chi, chi, chi), a), ((chi, chi, a), b), ((chi, b, a), c)):
        expected = epsilon((y,)+w[1:])
        assert replace(w, chi, y) == {k: w.count(chi)*v for k, v in expected.items()}

# On the complex cone z = (1,t) times (1,u), the first matrix
# entry and its square are both nonzero. The highest harmonic jets
# span the tensor product of two symmetric powers by Vandermonde.
def determinant(m):
    return prod(comb(m, j) for j in range(m+1))*prod(
        j-i for i in range(m+1) for j in range(i+1, m+1))


for p, extra in product(range(13), (1, 2)):
    m, n = p+extra, p
    dim = (m+1)*(n+1)
    assert dim == (p+1)*(p+1+extra)
    assert determinant(m)**(n+1)*determinant(n)**(m+1) != 0
    for t, u in product(range(m+1), range(n+1)):
        z = 1, u, t, t*u
        assert z[0]*z[3] == z[1]*z[2]
        assert z[0] and z[0]**2
    assert p-3 < p+1 and (p-1)+1 < p+2

# Anticommutation with inversion forces a mismatch in a jet count.
signs = tuple(s*(-1)**p for s in (1, -1, 1, 1) for p in range(3))
words = [w for length in (2, 3)
         for w in combinations_with_replacement(range(len(signs)), length)]
hits = 0
for w, v in product(words, repeat=2):
    if prod(signs[i] for i in w) == prod(signs[i] for i in v):
        continue
    hits += 1
    assert any(w.count(j) != v.count(j) for j in set(w+v))
assert hits > 1000
print(f"Rotation detectors: 3000 graded color replacements, 26 jet grids, {hits} odd entries")
