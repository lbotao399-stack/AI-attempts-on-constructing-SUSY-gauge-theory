"""Signed rotation, Jacobi and mass pair checks for the physical brackets."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb

pairs = list(combinations(range(4), 2))


def sign(p):
    return (-1)**sum(u > v for i, u in enumerate(p) for v in p[i+1:])


n = 0
sums = [0]*11
for p in permutations(range(4)):
    for s in product((-1, 1), repeat=4):
        if sign(p)*s[0]*s[1]*s[2]*s[3] != 1:
            continue
        n += 1
        v = sum(s[i] for i in range(4) if p[i] == i)
        f = star = 0
        for i, j in pairs:
            a, b = p[i], p[j]
            u = s[i]*s[j]
            if {i, j} == {a, b}:
                f += u*(1 if a < b else -1)
            if len({i, j, a, b}) == 4:
                star += u*sign([a, b, i, j])
        A, B = 1+Q(f+star, 2), 1+Q(f-star, 2)
        assert A*B == v*v
        for a, b in ((A, B), (B, A)):
            l = a-1
            for i, val in enumerate((v*v, v*v*(a-2), v*v*(b-2), v*f,
                                     a*f, b*f, v*v*f, l*v*v,
                                     l*v*v*(a-2), l*v*v*(b-2),
                                     l*l*(b*b-3*b+1))):
                sums[i] += val
assert n == 192 and sums == [2*n*k for k in (1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1)]


def rank(rows):
    basis = {}
    for r in rows:
        r = [Q(x) for x in r]
        for i in range(len(r)):
            u = r[i]
            if not u:
                continue
            if i not in basis:
                basis[i] = [x/u for x in r]
                break
            r = [x-u*y for x, y in zip(r, basis[i])]
    return len(basis)


def jacobi(d):
    # Image of T_a on a symmetric spinor S_bc.
    variables = list(product(range(d), repeat=3))

    def equation(i, j, s):
        return [int(k == i) + s*int(k == j) for k in variables]

    sym = [equation((a,b,c), (a,c,b), -1) for a,b,c in variables]
    skew = [equation((a,b,c), (b,a,c), 1) for a,b,c in variables]
    assert rank(sym+skew) == d**3
    assert rank(sym) < d**3 and rank(skew) < d**3
    # Wrong Jacobi sign admits completely symmetric tensors.
    assert rank(sym+[[int(k == (a,b,c))-int(k == (b,a,c))
                      for k in variables] for a,b,c in variables]) == d**3-comb(d+2, 3)


for d in range(2, 5):
    jacobi(d)

# A real basis of the complexified quaternion matrices uses 1 and i*Pauli.
# Stripping the nonzero phase of each direction leaves these rows.
axes = [[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, -1, 0], [1, 0, 0, -1]]
probes = []
for row in axes:
    # Single contractions of X1 X2 Y1 Y2. Move the contracted letters
    # together, keeping the unpaired X to the left of the unpaired Y.
    vec = [0]*4
    for i, j in product(range(2), repeat=2):
        vec[2*(1-i)+1-j] += (-1)**(1+j-i)*row[2*i+j]
    probes.append(vec)
assert rank(probes) == 4 and rank(probes[:-1]) == 3
print("Brackets: 192 rotations in both chiralities, 3 Jacobi ranks and 4 mass probes")
