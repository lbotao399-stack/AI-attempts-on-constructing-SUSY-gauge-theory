"""Exact finite controls for complement_block_response.md; standard library only.

These are algebra/finite-kernel controls, not original SU(2) gauge integrals.
Run: python -I -B outputs/verify_complement_response.py
"""
from fractions import Fraction as Q
from itertools import product


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def inverse(a):
    n = len(a)
    rows = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    for j in range(n):
        p = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[p] = rows[p], rows[j]
        scale = rows[j][j]
        rows[j] = [x/scale for x in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x, y in zip(rows[i], rows[j])]
    return [r[n:] for r in rows]


def determinant(a):
    rows = [[Q(x) for x in row] for row in a]
    n, ans = len(a), Q(1)
    for j in range(n):
        p = next((i for i in range(j, n) if rows[i][j]), None)
        if p is None:
            return Q(0)
        if p != j:
            rows[j], rows[p] = rows[p], rows[j]
            ans = -ans
        pivot = rows[j][j]
        ans *= pivot
        for i in range(j+1, n):
            scale = rows[i][j]/pivot
            for k in range(j+1, n):
                rows[i][k] -= scale*rows[j][k]
    return ans


def pfaffian(a):
    n = len(a)
    if n == 0:
        return Q(1)
    return sum((-1)**(j+1)*a[0][j]*pfaffian(
        [[a[r][s] for s in range(n) if s not in (0, j)]
         for r in range(n) if r not in (0, j)]) for j in range(1, n))


def normalized_tilt_controls():
    count, sharp = 0, 0
    for k in range(1, 51):
        base = [Q(2, 12+k), Q(3+k, 12+k), Q(7, 12+k)]
        weights = [Q(1+k), Q(2*k+3), Q(7+k*k)]
        z = sum(p*w for p, w in zip(base, weights))
        tilted = [p*w/z for p, w in zip(base, weights)]
        tv = sum(abs(p-q) for p, q in zip(base, tilted))/2
        # TV <= tanh(log(max(weights)/min(weights))/4), without logs.
        assert ((1+tv)/(1-tv))**2 <= max(weights)/min(weights)
        assert sum(tilted) == 1
        count += 1
    for k in range(2, 35):
        base = [Q(k, k+1), Q(1, k+1)]
        weights = [Q(1), Q(k*k)]
        z = sum(p*w for p, w in zip(base, weights))
        tv = sum(abs(p-p*w/z) for p, w in zip(base, weights))/2
        assert tv == Q(k-1, k+1)
        assert ((1+tv)/(1-tv))**2 == k*k
        sharp += 1
    return count, sharp


def pfaffian_derivative_controls():
    count = 0
    ds = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    dt = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    for si, ti in product(range(5), repeat=2):
        s, t = Q(si, 5), Q(ti, 7)
        a = [[0, 3+s, 1, 2], [-3-s, 0, 1, 1],
             [-1, -1, 0, 4+t], [-2, -1, -4-t, 0]]
        pf = (3+s)*(4+t)+1
        r = inverse(a)
        assert pfaffian(a) == pf
        assert determinant(a) == pf*pf
        assert trace(matmul(r, ds))/2 == (4+t)/pf
        assert -trace(matmul(matmul(matmul(r, dt), r), ds))/2 == 1/(pf*pf)
        count += 1
    return count


def full_pfaffian_kernel_controls():
    states = list(product((0, 1), repeat=4))
    weights = []
    for x in states:
        h = [[Q(5+x[i]) if i == j else Q(-1) if abs(i-j) == 1 else Q(0)
              for j in range(4)] for i in range(4)]
        a = [[Q(0) for _ in range(8)] for _ in range(8)]
        for i, j in product(range(4), repeat=2):
            a[i][4+j], a[4+j][i] = h[i][j], -h[i][j]
        pf = pfaffian(a)
        assert pf == determinant(h) > 0
        local = 1
        for i in range(3):
            local *= 3 if x[i] == x[i+1] else 1
        weights.append(pf*local)
    total = sum(weights)
    mu = [w/total for w in weights]

    def heatbath(block):
        outside = set(range(4))-set(block)
        ans = []
        for x in states:
            allowed = [all(x[j] == y[j] for j in outside) for y in states]
            z = sum(w for w, ok in zip(weights, allowed) if ok)
            ans.append([w/z if ok else Q(0) for w, ok in zip(weights, allowed)])
        return ans

    pa, pb, union = heatbath({0, 1}), heatbath({1, 2}), heatbath({0, 1, 2})
    composed = matmul(pa, pb)
    row_checks, balance = 0, 0
    for kernel in (pa, pb, union, composed):
        for row in kernel:
            assert sum(row) == 1
            row_checks += 1
        assert matmul([mu], kernel)[0] == mu
    for kernel in (pa, pb, union):
        for i, j in product(range(16), repeat=2):
            assert mu[i]*kernel[i][j] == mu[j]*kernel[j][i]
            balance += 1
    assert composed != union
    assert matmul(pa, pb) != matmul(pb, pa)
    # Sampling only core {0} from the {0,1}-marginal leaves old buffer {1}.
    # It is stochastic but not a heat-bath kernel of the original law.
    core_only = [[Q(0) for _ in states] for _ in states]
    for i, x in enumerate(states):
        marginal = [sum(pa[i][k] for k, y in enumerate(states) if y[0] == c)
                    for c in (0, 1)]
        for j, y in enumerate(states):
            if x[1:] == y[1:]:
                core_only[i][j] = marginal[y[0]]
    after = matmul([mu], core_only)[0]
    defect = sum(abs(x-y) for x, y in zip(mu, after))/2
    assert defect > 0
    # Common exteriors except site 3: local action does not reach core {0}.
    # Verify exact normalized tilt by the ENTIRE Pfaffian, not a block minor.
    tilt_count = 0
    p0 = heatbath({0})
    pfs = [weights[i] / (3**sum(x[j] == x[j+1] for j in range(3)))
           for i, x in enumerate(states)]
    for x1, x2 in product((0, 1), repeat=2):
        old = [states.index((c, x1, x2, 0)) for c in (0, 1)]
        new = [states.index((c, x1, x2, 1)) for c in (0, 1)]
        p = [p0[old[0]][k] for k in old]
        q = [p0[new[0]][k] for k in new]
        tilt = [pfs[b]/pfs[a] for a, b in zip(old, new)]
        z = sum(v*w for v, w in zip(p, tilt))
        assert q == [v*w/z for v, w in zip(p, tilt)]
        assert tilt[0] != tilt[1]  # The full Pf has a nonzero remote effect.
        tilt_count += 1
    return row_checks, balance, tilt_count, defect


def geometry_controls():
    count, radial = 0, 0
    for side in range(3, 101):
        volume = side**4
        halo = (side+2)**4-volume
        shell = volume-(side-2)**4
        cost = Q(halo*shell, volume)
        assert cost == Q(64*(side*side-1)*(side**4+4), side**4)
        assert cost > 1
        count += 1
    q = Q(2, 3)
    for dim in range(1, 5):
        for side in (3, 4, 5):
            cells = list(product(range(side), repeat=dim))
            def dist(x):
                return sum(min(c, side-c) for c in x)
            infinite = ((1+q)/(1-q))**dim
            assert sum(q**dist(x) for x in cells) <= infinite
            for a in range(0, 8):
                tail = sum(q**(2*dist(x)) for x in cells if dist(x) >= a)
                assert tail <= q**a*infinite
                radial += 1
    return count, radial


def changing_support_control():
    # Identical positive weights, but exterior-dependent allowed sets.
    p, q = [Q(1), Q(0)], [Q(0), Q(1)]
    assert sum(abs(a-b) for a, b in zip(p, q))/2 == 1
    return 1


if __name__ == '__main__':
    print('normalized_tilt ordinary sharp:', *normalized_tilt_controls())
    print('pfaffian_derivative fixtures:', pfaffian_derivative_controls())
    rows, balance, tilts, defect = full_pfaffian_kernel_controls()
    print('full_pfaffian kernels rows detailed_balance remote_tilts:', rows, balance, tilts)
    print('core_only_invariance_defect_TV:', defect)
    print('geometry 4d_shell periodic_tail:', *geometry_controls())
    print('exterior_dependent_support:', changing_support_control())
