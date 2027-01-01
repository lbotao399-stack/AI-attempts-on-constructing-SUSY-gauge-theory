"""Exact polynomial checks for cone-completion.md. No lattice or spectral fit."""
from itertools import product

I = range(2)
BASIS = range(8)   # A, psi1, psi2, f, B, barpsi1, barpsi2, barf
a = 6
eps = ((0, 1), (-1, 0))
odd = (0, 1, 1, 0)*2
u = tuple(tuple(int(i == j) for j in BASIS) for i in BASIS)
zero = (0,)*8


def combine(*terms):
    return tuple(sum(s*v[i] for s, v in terms) for i in BASIS)


def act(m, x):
    return combine(*zip(x, m))


def transpose(p):
    return {(i, j): p[j, i] for i, j in p}


def check(entries):
    p = dict(zip(product(I, repeat=2), entries))
    D = p[0, 1]*p[1, 0]-p[0, 0]*p[1, 1]

    def slash(d, base, j):
        return combine((d[0, j], u[base+2]), (-d[1, j], u[base+1]))

    def qmat(chirality, i, s):
        b, c = (4, 0) if chirality else (0, 4)
        d = transpose(p) if chirality else p
        q = [zero]*8
        q[b] = u[b+1+i]
        for j in I:
            q[b+1+j] = combine((eps[i][j], u[b+3]))
            q[c+1+j] = combine((a*s*d[i, j], u[c]))
        q[c+3] = combine((a*s, slash(transpose(d), c, i)))
        return q

    left = {(h, i): qmat(h, i, 1) for h, i in product(I, repeat=2)}
    right = {(h, i): qmat(h, i, -1) for h, i in product(I, repeat=2)}
    for (h, i), q in left.items():
        for (g, j), r in left.items():
            coefficient = 0 if h == g else a*(p[j, i] if h else p[i, j])
            for k in BASIS:
                assert combine((1, act(q, r[k])), (1, act(r, q[k])),
                               (-coefficient, u[k])) == zero

    for h in I:
        b, c = (4, 0) if h else (0, 4)
        d = transpose(p) if h else p
        pairs = {(b, c): 1, (b+3, c+3): a*a*D}
        for i, j in product(I, repeat=2):
            pairs[b+1+i, c+1+j] = a*d[i, j]
        for key in left:
            # Sparse entries of Q_left^T K + parity K Q_right.
            residual = {}
            for (row, col), value in pairs.items():
                for k in BASIS:
                    x = value * left[key][k][row]
                    y = (-1)**odd[row] * value * right[key][k][col]
                    residual[k, col] = residual.get((k, col), 0) + x
                    residual[row, k] = residual.get((row, k), 0) + y
            assert all(v == 0 for v in residual.values())

        current = {}
        for j, k, i in product(I, repeat=3):
            current[j, k, i] = combine((d[j, k], u[b+1+i]),
                                       (2*eps[i][j], slash(d, b, k)))
        for k in I:
            assert combine((1, current[1, k, 0]), (-1, current[0, k, 1]),
                           (-3, slash(d, b, k))) == zero
        for i in I:
            assert combine(*[(-eps[j][r]*eps[k][s]*d[r, s], current[j, k, i])
                             for j, k, r, s in product(I, repeat=4)]) == zero
        for j, k, i, l in product(I, repeat=4):
            v = current[j, k, i]
            y = eps[i][j]*d[l, k]+eps[l][j]*d[i, k]
            assert act(left[h, l], v) == combine((y, u[b+3]))
            z = d[j, k]*d[i, l]+2*eps[i][j]*eps[l][k]*D
            assert act(left[1-h, l], v) == combine((a*z, u[b]))
        for i, j in product(I, repeat=2):
            assert act(left[1-h, i], slash(d, b, j)) == combine((a*eps[i][j]*D, u[b]))
            assert act(left[h, i], slash(d, b, j)) == combine((d[i, j], u[b+3]))


if __name__ == "__main__":
    # All residuals have degree at most three in each coordinate.
    for entries in product(range(-1, 3), repeat=4):
        check(entries)
    print("Cone numerator: both chiralities, all brackets, traces, currents and pairings on 4^4 grid")
