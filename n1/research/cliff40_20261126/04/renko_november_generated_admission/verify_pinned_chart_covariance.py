"""Exact finite controls for the written pinned-chart covariance argument.

The tests use linearized four-dimensional gauge paths, rational kernels and
SU(2) links. They do not integrate the physical Gibbs measure or establish
infinite-volume clustering. Run with Python 3, using only its standard library.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb


DIM, L, FINE = 4, 3, 6
ZERO = (0,) * DIM
ONE = (1, 0, 0, 0)


def move(point, axis, sign=1):
    out = list(point)
    out[axis] += sign
    return tuple(out)


def shift(a, b):
    return tuple(x + y for x, y in zip(a, b))


def periodic(point):
    return tuple(x % FINE for x in point)


def field(point, axis, seed):
    x, y, z, t = periodic(point)
    return ((11*x*x + 7*y*t + 3*t*x + 5*y*z + seed*z*z + 9*t
             + (axis + 1) * (x*z + 5*t + seed*y)
             + (seed + 2) * (x*y*t + axis*z*t)) % 29) - 14


def path_sum(origin, steps, seed):
    here = origin
    total = 0
    for axis, sign in steps:
        dest = move(here, axis, sign)
        total += sign * field(here if sign == 1 else dest, axis, seed)
        here = dest
    return total


def rectangle_template(offset, axis):
    """Rooted hikes + oriented edge minus the straight coarse transport.
    Sort axes by adjacent swaps. The swap boundary is a signed unit face.
    """
    target = move(offset, axis)
    crosses = target[axis] == 2
    off_y = move(target, axis, -L) if crosses else target
    def hike(off):
        return [(j, 1 if value > 0 else -1)
                for j, value in enumerate(off) for _ in range(abs(value))]
    raw = hike(offset) + [(axis, 1)] + [(j, -s) for j, s in reversed(hike(off_y))]
    word = raw + ([(axis, -1)] * L if crosses else [])
    faces = []
    while True:
        loc = ZERO
        for i, (j, s) in enumerate(word[:-1]):
            k, t = word[i + 1]
            if j > k:
                base = loc
                if s < 0:
                    base = move(base, j, -1)
                if t < 0:
                    base = move(base, k, -1)
                faces.append((base, k, j, -s*t))
                word[i], word[i + 1] = word[i + 1], word[i]
                break
            loc = move(loc, j, s)
        else:
            break
    assert all(sum(s for j,s in word if j == k) == 0 for k in range(DIM))
    return raw, crosses, faces


def gauge_hikes():
    totals = Counter()
    for off in product(range(-1, 2), repeat=DIM):
        for axis in range(DIM):
            raw, crosses, faces = rectangle_template(off, axis)
            for origin in product((0, L), repeat=DIM):
                for seed in (1, 4, 9):
                    rooted = path_sum(origin, raw, seed)
                    straight = path_sum(origin, [(axis, 1)] * L, seed) if crosses else 0
                    curls = []
                    for base, j, k, sign in faces:
                        word = [(j, 1), (k, 1), (j, -1), (k, -1)]
                        curls.append(sign * path_sum(shift(origin, base), word, seed))
                    assert rooted - straight == sum(curls)
                    assert rooted**2 <= 2*straight**2 + 2*len(curls)*sum(c*c for c in curls)
                    totals["hike"] += 1
                    if crosses:
                        totals["crossing"] += 1
    return totals


def frame_hessian():
    tests = 0
    for n in (2, 3, 5, 9, 27):
        for seed in range(1, 13):
            vectors = [[0, 0, 0]] + [[(seed + k*j*j + j**3) % 11 - 5
                                       for k in range(1, 4)] for j in range(1, n)]
            norm2 = sum(x*x for v in vectors for x in v)
            total = sum((x-y)**2 for a in vectors for b in vectors for x,y in zip(a,b))
            # Patch.score at the identity averages the same unmarked pair
            # Hessian over orders; all three SU(2) tangent colours are present.
            assert total == 2*n*norm2 - 2*sum(sum(v[k] for v in vectors)**2 for k in range(3))
            assert total >= 2*norm2
            tests += 1
    return tests


def distance(x, y, n):
    return min(abs(x-y), n-abs(x-y))


def gradient_transport():
    """Variable weighted graph Hessians and coordinatewise reflection projections.
    Exact rational matrices check a finite product and weighted row/column loss.
    """
    theta, step = F(9, 8), F(1, 10)
    decay = 1 - step * (1 - 4 * (theta-1))
    controls = Counter()
    for n in (5, 6, 9, 12):
        for root in range(n):
            weight = [theta**distance(i, root, n) for i in range(n)]
            v = [F(i == root) for i in range(n)]
            for time in range(1, 15):
                c = [F(1 + (i + time*i + time) % 4, 2) for i in range(n)]
                mass = [F(2 + (time + 2*i) % 3, 2) for i in range(n)]
                rows = []
                for i in range(n):
                    row = {(i-1) % n: step*c[i-1], (i+1) % n: step*c[i],
                           i: 1 - step*(mass[i] + c[i-1] + c[i])}
                    assert min(row.values()) >= 0
                    rows.append(row)
                for i in range(n):
                    assert sum(w * weight[i]/weight[j] for j, w in rows[i].items()) <= decay
                    assert sum(row.get(i, 0) * weight[j]/weight[i] for j, row in enumerate(rows)) <= decay
                    controls["Schur"] += 1
                v = [sum(a*v[j] for j,a in row.items())
                     if (time + 3*i) % 11 else 0 for i,row in enumerate(rows)]
                assert sum((x*w)**2 for x,w in zip(v,weight)) <= decay**(2*time)
                controls["transport"] += 1
    return controls


def cube_and_budget():
    checks = Counter()
    states = list(product(range(-2,3), repeat=2))
    for cut in (1, 2):
        for seed in range(1, 21):
            weights = [1 + (3*x*x + y**2 + seed*x*y) % 23 for x,y in states]
            block = [i for i,(x,y) in enumerate(states) if abs(x) <= cut and abs(y) <= cut]
            full = range(len(states))
            def mean(indices, obs):
                return F(sum(weights[i]*obs(*states[i]) for i in indices), sum(weights[i] for i in indices))
            f = lambda x,y: F(x*y, 4)
            g = lambda x,y: F((x-y)**2, 16)
            def cov(indices):
                return mean(indices, lambda x,y:f(x,y)*g(x,y)) - mean(indices,f)*mean(indices,g)
            bad = 1 - F(sum(weights[i] for i in block), sum(weights))
            assert abs(cov(full) - cov(block)) <= 6*bad
            checks["cube"] += 1
    # Integer upper majorants, including the period collar on dyadic strengths:
    # B=ceil(log(2^k)^2) <= k^2. These examples take fixed surrogate constants.
    for k, overhead in product((1024, 2048, 4096, 8192), (10**2, 10**10, 10**50)):
        beta, b_upper = 2**k, k*k
        side = 100*(b_upper + 1)
        fine = (L*side)**4
        diameter = 2*side
        assert L*side >= 100*(b_upper + 1)
        assert fine*(overhead + 6*k) + diameter + 2*fine.bit_length() + k <= beta//16
        checks["budget"] += 1
    return checks


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def quaternion(a,b,c):
    s = a*a + b*b + c*c
    return tuple(F(v, 1+s) for v in (1-s, 2*a, 2*b, 2*c))


def square(x):
    return sum(v*v for v in x)


def staples():
    checks = Counter()
    minus = tuple(-x for x in ONE)
    half = (F(-1,2), F(1,2), F(1,2), F(1,2))
    assert square(half) == 1 and mul(half, half) == inv(half)
    # Actual six distinct oriented return paths, based at head of edge (0,axis0).
    returns = [[(axis,s), (0,-1), (axis,-s)] for axis in range(1,4) for s in (-1,1)]
    signed_edges = []
    for path in returns:
        point = move(ZERO,0)
        edges = []
        for axis,sign in path:
            dest = move(point,axis,sign)
            edges.append(((periodic(point if sign==1 else dest),axis),sign))
            point = dest
        assert point == ZERO
        signed_edges.append(edges)
    all_edges = [edge for path in signed_edges for edge,_ in path]
    assert len(set(all_edges)) == 18 and (ZERO,0) not in all_edges
    for selected, a in product(range(6), [quaternion(1,2,1), quaternion(0,1,2), half]):
        # Design exterior links to realize assigned returns exactly.
        for u in [ONE, minus, half, quaternion(1,2,-2), quaternion(2,0,1)]:
            intended = [ONE, minus, ONE, half, inv(half)]
            intended.insert(selected,a)
            links = {}
            for word, target in zip(signed_edges,intended):
                edge, sign = word[0]
                links[edge] = target if sign == 1 else inv(target)
            got = []
            for word in signed_edges:
                value = ONE
                for edge,s in word:
                    link = links.get(edge,ONE)
                    value = mul(value,link if s == 1 else inv(link))
                got.append(value)
            assert got == intended
            assert sum(mul(u,v)[0] for v in got) == mul(u,a)[0]
            checks["conditional_staples"] += 1
            opposite = tuple(-v for v in a)
            p, q = mul(u,a), mul(u,opposite)
            assert (1-p[0]) + (1-q[0]) == 2
            assert max(1-p[0], 1-q[0]) >= 1
            checks["incompatible_pair"] += 1
    return checks


# Three-colour local polynomial fixture for a singlet mass trace. This
# noncommuting finite family tests covariance of the derivatives, not a
# replacement model for the Wilson operator or the gauge expectation.
I3 = ((1,0,0),(0,1,0),(0,0,1))
Z3 = ((0,0,0),(0,0,0),(0,0,0))


def msum(*matrices):
    return tuple(tuple(sum(a[i][j] for a in matrices) for j in range(3)) for i in range(3))


def scaled(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def mm(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def trace(a):
    return sum(a[i][i] for i in range(3))


def skew(v):
    x,y,z = v
    return ((0,-z,y),(z,0,-x),(-y,x,0))


def transfer(v):
    x, y = skew(v[:3]), skew(v[3:])
    # 5T = 5I - M for eta=1/5, M=2I+X+Y+XY-2YX+X^2.
    return msum(scaled(3,I3), scaled(-1,x), scaled(-1,y), scaled(-1,mm(x,y)),
                scaled(2,mm(y,x)), scaled(-1,mm(x,x)))


def displaced(v, i, a, j=None, b=0):
    result = list(v)
    result[i] += a
    if j is not None:
        result[j] += b
    return result


def derivatives(v, i, j):
    # Central first differences are exact for a quadratic; the mixed
    # four-corner difference is exact also for i==j.
    t = transfer(v)
    def first(k):
        num = msum(transfer(displaced(v,k,1)),scaled(-1,transfer(displaced(v,k,-1))))
        assert all(x % 2 == 0 for row in num for x in row)
        return tuple(tuple(x//2 for x in row) for row in num)
    tab = msum(transfer(displaced(v,i,1,j,1)), t,
               scaled(-1,transfer(displaced(v,i,1))), scaled(-1,transfer(displaced(v,j,1))))
    return t, first(i), first(j), tab


def powers(t, n):
    rows = [I3]
    for _ in range(n):
        rows.append(mm(rows[-1],t))
    return rows


def marked_power(pows, ma, mb, mab, k):
    first, contact, ab, ba = Z3, Z3, Z3, Z3
    for a in range(k):
        right = pows[k-1-a]
        first = msum(first,mm(mm(pows[a],ma),right))
        contact = msum(contact,mm(mm(pows[a],mab),right))
        for b in range(k-1-a):
            c = k-2-a-b
            ab = msum(ab,mm(mm(mm(mm(pows[a],ma),pows[b]),mb),pows[c]))
            ba = msum(ba,mm(mm(mm(mm(pows[a],mb),pows[b]),ma),pows[c]))
    return first, contact, ab, ba


def numerator(v, n):
    # 2*5^(n+1) F_n equals this trace; use whole matrix before trace
    # in the ordered-insertion checks, since a trace can hide reordering.
    return msum(*(scaled(5**(n-k),t) for k,t in enumerate(powers(transfer(v),n))))


def diff_weights(degree):
    # Derivative at zero of the Lagrange interpolant on 0,...,degree.
    return [-sum(F(1,k) for k in range(1,degree+1))] + [
        F((-1)**(k+1)*comb(degree,k),k) for k in range(1,degree+1)]


def colour_singlet_jets():
    counts = Counter()
    seeds = [(1,0,2, -1,2,1), (0,2,-1, 2,1,-3), (-2,1,1, -1,-3,2)]
    proper = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    for n in (1,2,3):
        expectation = [0]*6
        absolute_moment = [0]*6
        mass = 0
        for v in seeds:
            assert mm(skew(v[:3]),skew(v[3:])) != mm(skew(v[3:]),skew(v[:3]))
            scalar = trace(numerator(v,n))
            w = 1 + scalar*scalar
            for h in proper:
                assert h[0]*h[1]*h[2] == 1
                # A single proper rotation is applied simultaneously to both
                # link vectors. These are the adjoint images of 1,i,j,k.
                vv = [x*h[i%3] for i,x in enumerate(v)]
                rotated = tuple(tuple(x*h[i]*h[j] for j,x in enumerate(row))
                                for i,row in enumerate(transfer(v)))
                assert transfer(vv) == rotated and trace(numerator(vv,n)) == scalar
                mass += w
                for i in range(6):
                    firsts = []
                    for point in (v,vv):
                        t,ma,mb,mab = derivatives(point,i,i)
                        pp = powers(t,n)
                        firsts.append(sum(5**(n-k)*trace(marked_power(pp,ma,mb,mab,k)[0])
                                          for k in range(1,n+1)))
                    assert firsts[1] == h[i%3]*firsts[0]
                    expectation[i] += w*firsts[1]
                    absolute_moment[i] += w*abs(firsts[1])
                    counts["colour_gradient_equivariance"] += 1
        for i in range(6):
            assert F(expectation[i],mass) == 0 and absolute_moment[i] > 0
            counts["singlet_mean_gradient"] += 1

    # Independent oracle: unmarked values at an interpolation grid, using
    # bidegree <=2n. Includes repeated- and distinct-coordinate derivatives.
    for n in (1,2,3):
        lagrange = diff_weights(2*n)
        for v in seeds[:2]:
            for i,j in ((0,0),(0,1),(0,3),(0,4),(1,5),(3,4)):
                t,ma,mb,mab = derivatives(v,i,j)
                pp = powers(t,n)
                sums = [Z3]*4
                for k in range(1,n+1):
                    pieces = marked_power(pp,ma,mb,mab,k)
                    sums = [msum(old,scaled(5**(n-k),value))
                            for old,value in zip(sums,pieces)]
                first, contact, ab, ba = sums
                oracle1 = msum(*(scaled(wa,numerator(displaced(v,i,a),n))
                                 for a,wa in enumerate(lagrange)))
                oracle2 = msum(*(scaled(wa*wb,numerator(displaced(v,i,a,j,b),n))
                                 for a,wa in enumerate(lagrange) for b,wb in enumerate(lagrange)))
                assert first == oracle1 and msum(contact,ab,ba) == oracle2
                counts["ordered_Hessian_interpolation"] += 1
                if trace(oracle2) != 0:
                    counts["nonzero_singlet_Hessian"] += 1
                if contact != Z3:
                    counts["nonzero_same_factor_contact"] += 1
                if ab != ba and ab != Z3 and ba != Z3:
                    counts["distinct_noncommuting_orders"] += 1
    assert min(counts[k] for k in ("nonzero_singlet_Hessian","nonzero_same_factor_contact",
                                    "distinct_noncommuting_orders")) > 0
    for n in (5,8,11):
        for y,i,j in product(range(n),repeat=3):
            di,dj,dij = distance(i,y,n),distance(j,y,n),distance(i,j,n)
            perimeter = di+dj+dij
            for b,s in ((3,1),(2,3),(1,2)):
                assert perimeter >= 2*di and perimeter >= di+dj
                assert 2*s*di-2*b*perimeter <= -(2*b-s)*(di+dj)
                counts["Hessian_perimeter"] += 1
    return counts


def main():
    components = gauge_hikes()
    components["frame_Hessian"] = frame_hessian()
    for run in (gradient_transport, cube_and_budget, staples, colour_singlet_jets):
        components.update(run())
    for name, count in components.items():
        print(f"PASS {name} {count}")
    print("Finite arithmetic and geometry controls only.")


if __name__ == "__main__":
    main()
