"""Exact finite controls for scalar_reference_selection.md (Python standard library).

These controls are not a sampler for the Wilson--Majorana coarse law.
They check complete incident-loop geometry, quaternion differentiation,
Hilbert projection algebra, and explicitly labelled analytic fixtures.
"""
from fractions import Fraction as F
from math import comb
from random import Random


def qmul(a, b):
    w, x, y, z = a
    s, u, v, r = b
    return (w*s-x*u-y*v-z*r, w*u+x*s+y*r-z*v,
            w*v-x*r+y*s+z*u, w*r+x*v-y*u+z*s)


def qinv(q):
    return (q[0], -q[1], -q[2], -q[3])


ONE = (F(1), F(0), F(0), F(0))
AXES = ((F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(0), F(0), F(0), F(1)))


def rational_unit(i):
    a, b, c = i % 5 - 2, (i // 5) % 5 - 2, (i // 25) % 5 - 2
    n = a*a+b*b+c*c
    return (F(1-n, 1+n), F(2*a, 1+n), F(2*b, 1+n), F(2*c, 1+n))


def move(x, mu, sign, period):
    z = list(x)
    z[mu] = (z[mu] + sign) % period
    return tuple(z)


def loop(start, steps, period):
    x, out = start, []
    for mu, sign in steps:
        y = move(x, mu, sign, period)
        out.append(((x if sign == 1 else y, mu), sign))
        x = y
    assert x == start
    assert len({e for e, _ in out}) == len(out)
    return out


def incidence(path):
    return dict(path)


def dot(a, b):
    return sum(v*b.get(k, 0) for k, v in a.items())


def product(path, field):
    result = ONE
    for edge, sign in path:
        v = field[edge] if sign == 1 else qinv(field[edge])
        result = qmul(result, v)
    return result


def inverse(matrix):
    n = len(matrix)
    a = [[F(x) for x in row] + [F(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if a[i][col])
        a[col], a[pivot] = a[pivot], a[col]
        scale = a[col][col]
        a[col] = [x/scale for x in a[col]]
        for row in range(n):
            if row != col:
                scale = a[row][col]
                a[row] = [x-scale*y for x, y in zip(a[row], a[col])]
    return [row[n:] for row in a]


def mv(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


def scalar(u, v):
    return sum(x*y for x, y in zip(u, v))


def geometry_and_derivatives():
    count = 0
    for period in (8, 10):
        x = (1, 0, 0, 0)
        b = (x, 0)
        faces = [loop(x, [(0, 1), (nu, sign), (0, -1), (nu, -sign)], period)
                 for nu in (1, 2, 3) for sign in (1, -1)]
        # Start at b inside the lower long side of a 3 x 2 rectangle.
        rectangle = loop(x, [(0, 1)]*2 + [(1, 1)]*2 + [(0, -1)]*3
                         + [(1, -1)]*2 + [(0, 1)], period)
        assert len(rectangle) == 10
        all_edges = set().union(*(set(dict(p)) for p in faces))
        assert len(all_edges) == 19
        assert all(set(dict(p)) & set(dict(rectangle)) == {b} for p in faces)
        vectors = list(map(incidence, faces))
        total = {edge: sum(v.get(edge, 0) for v in vectors) for edge in all_edges}
        assert [dot(v, total) for v in vectors] == [9]*6
        assert dot(incidence(rectangle), total) == 6
        assert dot(total, total) == 54
        union = sorted(all_edges | set(dict(rectangle)))
        for seed in range(12):
            field = {e: rational_unit(i+13*seed) for i, e in enumerate(union)}
            for path in faces + [rectangle]:
                q = product(path, field)
                assert sum(z*z for z in q) == 1
                for colour, axis in enumerate(AXES, 1):
                    # b is literally first and positive: derivative is A Q.
                    dq = qmul(axis, q)
                    ddq = qmul(axis, dq)
                    assert dq[0] == -q[colour]
                    assert dq[colour] == q[0]
                    assert -ddq[0] == q[0]
                    count += 1
    return count


def projection_controls():
    rng = Random(138274)
    count = 0
    for trial in range(32):
        n, m = 11, 6
        ys = [[F(int(i == j) + rng.randrange(-2, 3), 7)
               for j in range(m)] for i in range(n)]
        for j in range(m):
            ys[j] = [F(int(j == k)) for k in range(m)]
        weights = [F(i+1, n*(n+1)//2) for i in range(n)]
        score = [F(rng.randrange(-8, 9), 5) for _ in range(n)]
        gram = [[sum(w*y[j]*y[k] for w, y in zip(weights, ys))
                 for k in range(m)] for j in range(m)]
        c = [-sum(w*y[j]*s for w, y, s in zip(weights, ys, score))
             for j in range(m)]
        a = mv(inverse(gram), c)
        fisher = sum(w*s*s for w, s in zip(weights, score))
        floor = fisher-scalar(c, a)
        assert floor >= 0
        g = sum(map(sum, gram))
        h = sum(c)
        kstar = h/g
        anisotropy = scalar(c, a)-h*h/g
        assert anisotropy >= 0
        for kappa in (F(-3, 2), F(0), F(11, 3), kstar):
            residual = sum(w*(s+kappa*sum(y))**2
                           for w, s, y in zip(weights, score, ys))
            diff = [kappa-v for v in a]
            assert residual == floor+scalar(diff, mv(gram, diff))
            assert residual == floor+anisotropy+g*(kappa-kstar)**2
            count += 1
    return count


def haar_fixture_controls():
    for j in range(1, 65):
        a = F(j, j+1)
        z = 1+a*a/4
        c = a/(2*z)
        cpp = (F(1, 4)+a*a/24)/z
        fisher = a*a/z
        kstar = 12*a/(6+a*a)
        assert kstar*cpp == c
        floor = fisher-c*c/cpp
        assert floor == a**4/(z*(6+a*a)) > 0
        # The five other incident faces each contribute 1/4 to the force Gram.
        g = cpp+F(5, 4)
        kwilson = c/g
        wilsonfloor = fisher-c*c/g
        assert wilsonfloor > floor
        assert fisher-2*kwilson*c+kwilson**2*g == wilsonfloor
    # SU(2) Haar Taylor coefficients for nu(t)=alpha(t)/t.
    def moment(n):
        return F(comb(2*n, n), (n+1)*4**n)
    for n in range(1, 65):
        assert (moment(n-1)-moment(n))*F(2*n-1, 3) == moment(n)
    return 128


def flat_noise_controls():
    # Algebraic identities hold for alpha=E Re(W), nu=alpha/t, rho=1-4 nu.
    for t in (100, 200, 1000, 10000):
        for a in (1-F(3, 2*t), 1-F(1, t)):
            nu = a/t
            rho = 1-4*nu
            diagonal = (1-rho**4)/4
            d_p = diagonal+5*a**6*nu
            d_c = 6*a**12*nu
            g = 6*diagonal+30*a**6*nu
            assert diagonal == nu*(4-24*nu+64*nu**2-64*nu**3)
            assert g == 6*d_p
            assert abs(t*d_p-9) <= F(100, t)
            assert abs(t*d_c-6) <= F(120, t)
            # Exact leading Gaussian covariance/force obstruction.
            v = [[F(4), F(1)], [F(1), F(10)]]
            d = [F(9), F(6)]
            vv = inverse(v)
            one = [F(1), F(1)]
            a0 = scalar(one, mv(vv, one))
            b0 = scalar(d, mv(vv, one))
            c0 = scalar(d, mv(vv, d))
            assert a0-b0*b0/c0 == F(1, 94)
    return 8


def six_face_obstruction_controls():
    gram = [[F(3*int(i == j)+1) for j in range(6)] for i in range(6)]
    ones = [F(1)]*6
    a = mv(inverse(gram), ones)
    assert a == [F(1, 9)]*6
    assert sum(a) == F(2, 3)
    conditional_variance = 10-scalar(ones, a)
    assert conditional_variance == F(28, 3)
    assert (1-sum(a))**2/conditional_variance == F(1, 84)
    count = 0
    for i in range(51):
        bp = F(i, 100)
        for j in range(11):
            bc = (F(1, 2)-bp)*F(j, 10)
            assert (bc+F(2, 3)*bp)/(3-bp) <= F(1, 6)
            assert (6+bc)/(3-bp) <= F(12, 5)
            count += 1
    assert F(1, 8)-F(4, 96) == F(1, 12)
    return count


if __name__ == '__main__':
    print('PASS complete six-face geometry and exact quaternion derivatives:', geometry_and_derivatives())
    print('PASS rational projection/decomposition controls:', projection_controls())
    print('PASS exact Haar/Ward fixture controls:', haar_fixture_controls())
    print('PASS flat-noise algebra controls:', flat_noise_controls())
    print('PASS six-face obstruction matrix and constant controls:', six_face_obstruction_controls())
    print('Scope: finite exact controls; no actual q sampling, no Lean replay, no C15 closure.')
