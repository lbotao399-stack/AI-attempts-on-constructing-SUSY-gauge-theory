"""Check the rank-two gauge Hessian multiplicity at N=2 without spin signs."""
from itertools import combinations, product
import sympy as s

sites = list(product((0, 1), repeat=4))
for mask in sites[1:]:
    nabla = []
    for j in range(4):
        T = s.zeros(16)
        for x, site in enumerate(sites):
            y = x ^ (1 << (3-j))
            T[x, y] = -1 if site[j] and mask[j] else 1
        nabla.append(T - s.eye(16))
    grad = s.Matrix.vstack(*nabla)
    curl = s.Matrix.vstack(*[
        s.Matrix.hstack(*(nabla[i] if k == j else -nabla[j] if k == i
                          else s.zeros(16) for k in range(4)))
        for i, j in combinations(range(4), 2)])
    lap = grad.T * grad
    assert curl * grad == s.zeros(96, 16)
    assert curl.T * curl + grad * grad.T == s.diag(lap, lap, lap, lap)
    # Analytic mode products before any AP sign on spinors.
    assert lap.det(method="domain-ge") == s.prod(
        sum(2 if mask[j] else 4*x[j] for j in range(4)) for x in sites)
print("N=2, 15/15 nontrivial adjoint-character Hessians and mode determinants")

# Rooted untwisted normal Hessian and the harmonic remainder of six sheets.
nabla = []
for j in range(4):
    T = s.zeros(16)
    for x in range(16):
        T[x, x ^ (1 << (3-j))] = 1
    nabla.append(T-s.eye(16))
grad = s.Matrix.vstack(*nabla)
planes = list(combinations(range(4), 2))
curl = s.Matrix.vstack(*[
    s.Matrix.hstack(*(nabla[i] if k == j else -nabla[j] if k == i
                      else s.zeros(16) for k in range(4)))
    for i, j in planes])
tree = {16*j+x for j in range(4) for x,u in enumerate(sites) if not any(u[j:])}
wraps = {16*j+(1 << (3-j)) for j in range(4)}
assert len(tree) == 15 and len(wraps) == 4 and not tree & wraps
free = sorted(set(range(64))-tree-wraps)
cuts = s.Matrix(64, 4, lambda row, j: int(row//16 == j and sites[row%16][j]))
basis = s.Matrix.hstack(grad[:, 1:], cuts, s.eye(64)[:, free])
assert abs(basis.det(method='domain-ge')) == 1
d = curl[:, free]
gram = d.T*d
pi = s.prod(4*sum(x) for x in sites[1:])
assert gram.det(method='domain-ge') == pi**2//16
sheet = s.Matrix(96, 6, lambda row, j: int(row//16 == j and
                 all(sites[row%16][i] for i in planes[j])))
harmonic = s.Matrix(96, 6, lambda row, j: s.Rational(1,4) if row//16 == j else 0)
assert sheet - d*gram.inv(method='DM')*d.T*sheet == harmonic
assert harmonic.T*harmonic == s.eye(6)
print("N=2, untwisted rooted basis, Hessian determinant, six harmonic sheets")

# Character identities used in the saturated trace formula.
triples = list(product((0, 1), repeat=3))
H = s.Matrix([[(-1)**sum(a*b for a,b in zip(x,y)) for x in triples] for y in triples])
assert H*H.T == 8*s.eye(8)
assert all(list(H.row(q)).count(-1) == 4 for q in range(1,8))
print("All eight electric characters orthogonal, four negative signs per nonzero twist")
