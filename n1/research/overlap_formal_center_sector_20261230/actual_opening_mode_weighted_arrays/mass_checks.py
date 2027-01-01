"""Finite rational diagnostics for ResponseMass.md. No gauge realization assumed."""
from fractions import Fraction as Q
from itertools import product


class Matrix(list):
    @property
    def T(self):
        return Matrix([list(a) for a in zip(*self)])

    def __matmul__(self, b):
        assert len(self[0]) == len(b)
        return Matrix([[sum(x*y for x, y in zip(a, c)) for c in b.T] for a in self])

    def __add__(self, b):
        assert len(self) == len(b) and len(self[0]) == len(b[0])
        return Matrix([[x+y for x, y in zip(a, c)] for a, c in zip(self, b)])

    def scale(self, t):
        return Matrix([[t*x for x in a] for a in self])

    def __sub__(self, b):
        return self + b.scale(-1)

    def invert(self):
        n = len(self)
        a = [list(row) + v for row, v in zip(self, eye(n))]
        d = Q(1)
        for i in range(n):
            j = next(j for j in range(i, n) if a[j][i])
            if j != i:
                a[j], a[i] = a[i], a[j]
                d = -d
            d *= a[i][i]
            a[i] = [Q(x)/a[i][i] for x in a[i]]
            for j in range(n):
                if j != i:
                    a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
        inv = Matrix([row[n:] for row in a])
        assert inv @ self == eye(n)
        return inv, d

    def hs2(self):
        return sum(x*x for row in self for x in row)


def eye(n):
    return Matrix([[int(i == j) for i in range(n)] for j in range(n)])


def pairs(blocks):
    # Complex pairs in the real quaternion subalgebra spanned by 1, j.
    return Matrix([sum(([a, b] if i == 0 else [-b, a] for a, b in row), [])
                   for row in blocks for i in range(2)])


def update(s, t):
    I = eye(6)
    S, H = Matrix(I[:2]).T, Matrix(I[2:]).T
    K = Matrix([[Q(x, 1+i//2) for x in row] for i, row in enumerate(I)])
    G = pairs([[(3, 1), (1, 2)], [(0, 0), (2, -1)]]).scale(Q(1, 9))
    X0, d = G.invert()
    X = H @ X0 @ H.T
    Y = eye(2).scale(s)
    F = S @ Y @ S.T + H @ G @ H.T
    L = pairs([[(1, 2), (3, 1), (2, 1)], [(0, 1), (1, 1), (2, 2)],
               [(2, -3), (1, 2), (1, 0)]]).scale(t)
    Ft = F + K @ L @ K
    core, ratio = (I + L @ K @ X @ K).invert()
    M = core @ L
    Xt = X - X @ K @ M @ K @ X
    St = S - X @ K @ M @ K @ S
    Tt = S - X.T @ K @ M.T @ K @ S
    Yt = Y + S.T @ K @ M @ K @ S
    Gti, dt = (H.T @ Ft @ H).invert()
    assert dt == d*ratio and Xt == H @ Gti @ H.T
    assert Ft @ St == S @ Yt and Tt.T @ Ft == Yt @ S.T
    inv, det = Ft.invert()
    Yti, dq = Yt.invert()
    assert dq == Yt.hs2()/2 and det == dt*dq
    graph = St @ Yti @ Tt.T
    assert inv == Xt + graph
    assert (K @ graph @ K).hs2()/2 == (K @ St).hs2()*(K @ Tt).hs2()/(4*dq)
    marks = [(Q(1, 3), K), (Q(2, 5), I-K), (Q(1, 7), I)]
    W2 = sum(((A @ A).scale(u) for u, A in marks), I.scale(0))
    mixed = sum(u*v*(A @ X @ B).hs2() for u, A in marks for v, B in marks)
    prod = W2 @ X @ W2 @ X.T
    assert mixed == sum(prod[i][i] for i in range(6))


def run():
    for s, n in product((0, Q(1, 50)), (-3, -1, 1, 3)):
        update(s, Q(n, 250))
    scores = 0
    for p, m, n, D in product((1, 2, 3), range(5), range(5), (0, 2, 1000)):
        # Take d/alpha = y^(2p), q = alpha*y^(2p+2)/r.
        rows = [(Q(1, 4), Q(1, 2), Q(m, 4), 2),
                (Q(2, 3), Q(1, 5), Q(n, 4), 11)]
        J = sum(l*a*y**(p+1) for l, a, y, r in rows)
        R = 1+D+sum(l*r for l, a, y, r in rows)
        weights = [(l*a, a*y**(2*p+2)/r) for l, a, y, r in rows]
        x = sum(w*q for w, q in weights)
        m14 = sum(w*q*q/(1+D*q) for w, q in weights)
        assert J*J <= R*x and m14 >= x*x/(1+D*x) >= J**4/(2*R**2)
        scores += 1
    for i in range(1, 17):
        w = Q(1, 2**i)
        local_sq = w*w+(1-w*w)*w**6
        assert local_sq/w**6 >= w**(-4)
        assert local_sq/w**3 <= 2/w
    print(f"ResponseMass OK: 8 paired updates, {scores} scores, 16 separated scales")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by removing -O.")
    run()
