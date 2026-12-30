"""Exact real Gram windows, conditional density and complex Wick diagnostics."""
from functools import lru_cache
from math import comb
import json
import sympy as sy


def window():
    # This small one-component fixture has crossing rows and a true principal cut.
    n = 5
    inc = sy.zeros(n-1, n)
    for i in range(n-1):
        inc[i, i], inc[i, i+1] = -1, 1
    L = sy.eye(n).col_join(inc)
    A = L.T*L
    j = sy.Matrix([1, 2, -1, 0, 3])
    rt = sy.zeros(n)
    for i in range(n):
        inds = list(range(max(0, i-1), min(n, i+2)))
        block = A.extract(inds, inds)
        cut = L.extract(range(2*n-1), inds)
        assert block == cut.T*cut
        kept = [r for r in range(2*n-1)
                if all(L[r, k] == 0 for k in range(n) if k not in inds)]
        omit = L.extract(kept, inds)
        assert omit.T*omit != block
        col = block.inv()[:, inds.index(i)]
        for k, v in zip(inds, col):
            rt[k, i] = v
    E0 = A*rt-sy.eye(n)
    C = (rt+rt.T)/2
    R = A.inv()
    assert C.is_positive_definite and rt != rt.T
    assert C-R == (R*E0+E0.T*R)/2
    assert A*(-rt.T*j)+j == -A*E0.T*R*j
    E = A*C-sy.eye(n)
    assert C.inv() == (sy.eye(n)+E).inv()*A
    assert C.inv() != A*(sy.eye(n)+E).inv()
    assert max(sum(abs(u) for u in E.row(k)) for k in range(n)) < 1
    inds = [0, 1, 3]
    M = C.extract(inds, inds)
    assert M.inv() != C.inv().extract(inds, inds)
    H = M[:2, :2]
    S = M[2:, 2:]-M[2:, :2]*H.inv()*M[:2, 2:]
    z = sy.Matrix(sy.symbols('z0:3'))
    mu = M[2:, :2]*H.inv()*z[:2, :]
    v = z[2:, :]-mu
    assert S.det()*H.det() == M.det()
    assert (z.T*M.inv()*z-z[:2, :].T*H.inv()*z[:2, :]-v.T*S.inv()*v)[0].expand() == 0
    # Check the endpoint determinant with one repeated end and noncommuting SPD C,M.
    K, K0 = 2, 3
    assert max(sum(abs(x) for x in C.row(k)) for k in range(n)) < K
    rho = sy.Rational(1, 256*K*K0)
    u = K0*rho
    assert u+2*u**2/(1-u) < sy.Rational(1, 64*K)
    budget = sy.diag(rho+2*rho**2, rho**2, rho**2)  # linear, returning and open chains
    test = M.inv()/2-16*budget
    assert test.is_positive_definite
    det = (sy.eye(3)-32*M*budget).det()
    assert 0 < det < 1
    return H, str(det), str(S.det())


def gaussian(variables, covariance):
    # Wick functional, real or complex comparison covariance.
    @lru_cache(maxsize=None)
    def moment(inds):
        if not inds:
            return 1
        return sum(covariance[inds[0], i]*moment(inds[1:k]+inds[k+1:])
                   for k, i in enumerate(inds[1:], 1))

    def integrate(poly):
        return sy.factor(sum(c*moment(tuple(i for i, e in enumerate(ex) for _ in range(e)))
                             for ex, c in sy.Poly(poly, *variables).terms()))
    return integrate


def wick(C):
    z0, z1, u, eps = sy.symbols('z0 z1 u eps', real=True)
    z = sy.Matrix([z0, z1])
    p = C.inv()
    dC = sy.Matrix([[2, -1], [-1, 0]])
    v = sy.Matrix([1+z0**2+2*z0, 0])
    div = v[0].diff(z0)
    alpha, beta = sy.Rational(3, 2), sy.Rational(2, 11)
    lam = alpha+sy.I*beta
    real = gaussian([z0, z1], C/alpha)
    assert sy.simplify(real(div-alpha*(v.T*p*z)[0])) == 0
    assert sy.simplify(real(div-lam*(v.T*p*z)[0])-(1-lam/alpha)*real(div)) == 0
    cov = (lam*(z.T*p*dC*p*z)[0]-sy.trace(p*dC))/2
    assert sy.simplify(real(cov)-(lam/alpha-1)*sy.trace(p*dC)/2) == 0
    # Two scalar coordinates, an off-diagonal covariance, and six actual polynomial jets.
    E = gaussian([z0, z1], C/lam)
    x, y = sy.symbols('x y')
    F = x**4*y**2+x*y+x**2*y**3+y+x**3
    B = sy.Matrix([u, u**2-1])
    def at(point):
        return {x: point[0], y: point[1]}
    Q = sy.Matrix([[1, 1], [1, -2]])
    moved = F.subs(at(B+eps*Q*z)).expand()
    correction = (Q*C*Q.T*sy.hessian(F, (x, y))).trace().subs(at(B))/(2*lam)
    assert correction != 0
    jet = sy.Poly(E(moved)-F.subs(at(B))-eps**2*correction, eps)
    assert all(sy.simplify(jet.nth(i)) == 0 for i in [0, 1, 2, 3, 5])
    assert jet.nth(4) != 0 and jet.nth(6) != 0
    for i in range(3):
        assert sy.simplify(E(moved.diff(u, i).expand().coeff(eps, 2))-correction.diff(u, i)) == 0
    # If one end varies and the odd term is discarded too early, it contributes.
    assert E(z0*moved.coeff(eps, 1)) != 0
    return str(sy.simplify(correction.subs(u, 2)))


def main():
    C, det, schur = window()
    bell = [1]
    for k in range(6):
        bell.append(sum(comb(k, j)*bell[j] for j in range(k+1)))
    assert bell == [1, 1, 2, 5, 15, 52, 203]
    print(json.dumps(dict(bell=bell, schur=schur, endpoint_determinant=det,
                          quadratic_at_two=wick(C), odd_end_term_nonzero=True,
                          uncentered_crossing_row_deletion_changes_gram=True),
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
