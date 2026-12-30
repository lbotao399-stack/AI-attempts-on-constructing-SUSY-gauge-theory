"""Exact local checks for #1655, written independently by the review agent.

Run with python3 -I -B private.py.  Only the standard library is used.
Conventions follow A/ward20_current_and_defect.md §2, W/planes §2 and
F/sources.md (14) at main 2132234d97c878a75827fbc268fe8642d228f42d.
No finite check of a probability estimate or a global index is intended.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

planes = tuple(combinations(range(1, 5), 2))
center = (1, 1, 1, 1)


def step(x, signed_axis):
    y = list(x)
    i = abs(signed_axis) - 1
    y[i] += 1 if signed_axis > 0 else -1
    assert 0 <= y[i] < 3
    return tuple(y)


def boundary(x, path):
    """Record positively labeled links and signs in traversal order."""
    y = x
    edges = []
    for d in path:
        z = step(y, d)
        edges.append(((y, d), 1) if d > 0 else ((z, -d), -1))
        y = z
    assert y == x
    return tuple(edges)


def clover(i, j):
    ring = (i, j, -i, -j)
    return [boundary(center, ring[r:] + ring[:r]) for r in range(4)]


def linearize(leaves):
    # U(t) = exp(t T_a).  Differentiating (U - U^-1) / 8 gives T_a / 4.
    coeff = Counter()
    for face in leaves:
        for edge, sign in face:
            coeff[edge] += Q(sign, 4)
    return coeff


private = [(step(center, i), j) for i, j in planes]
leaves = [clover(*p) for p in planes]
linear = [linearize(c) for c in leaves]
assert len(set(private)) == 6
for i, c in enumerate(leaves):
    for j, e in enumerate(private):
        visits = [s for face in c for edge, s in face if edge == e]
        assert visits == ([1] if i == j else [])
        assert linear[i][e] == Q(i == j, 4)

# Full open curl on the 3^4 grid.  The row and column incidence bounds
# also follow geometrically from four edges and at most 2(4-1) faces.
faces = [boundary(x, (i, j, -i, -j))
         for x in product(range(3), repeat=4)
         for i, j in planes if x[i-1] < 2 and x[j-1] < 2]
degrees = Counter(edge for face in faces for edge, _ in face)
assert len(faces) == 216 and len(degrees) == 216
assert max(map(len, faces)) == 4 and max(degrees.values()) == 6
print("24 oriented leaves, 6 private positive bonds, derivative I_6/4")
print("3^4 open curl: 216 faces, 216 links, max incidence 4 x 6")


# A quaternion (s,v) represents s I - i v.sigma. Then
# (U-U^-1)/8 = sum_a (v_a/2) T_a for T_a = -i sigma_a/2.
unit = (Q(1), Q(0), Q(0), Q(0))


def multiply(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g,
            a*g - b*h + c*e + d*f, a*h + b*g - c*f + d*e)


def holonomy(face, links):
    q = unit
    for edge, sign in face:
        v = links.get(edge, unit)
        q = multiply(q, (v[0], *(sign*t for t in v[1:])))
    assert sum(t*t for t in q) == 1
    return q


t = Q(1, 10000)
scalar = (1 - t*t) / (1 + t*t)
vector = 2*t / (1 + t*t)
assert scalar*scalar + vector*vector == 1
assert 16 * (2 - 2*scalar) < Q(1, 960)**2   # four unitary factors
assert planes[:3] == ((1, 2), (1, 3), (1, 4))
links = {e: (scalar, *(vector*(i == j) for j in range(3)))
         for i, e in enumerate(private[:3])}
F = [[sum(holonomy(face, links)[a+1] for face in c) / 2
      for c in leaves] for a in range(3)]
alpha = t / (1+t*t)
assert F == [[alpha*(i == j) for j in range(6)] for i in range(3)]
assert alpha > 0
print(f"F = {alpha} [I_3 | 0], det(F_12,F_13,F_14) = {alpha**3}")
print("The three-column determinant for Y=F/g is nonzero for every g>0.")
