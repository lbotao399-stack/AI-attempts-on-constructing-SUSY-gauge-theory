"""Side-9 compact-adjoint collar regression (no external fields or GPU)."""
import itertools
import math
import numpy as np

N = 9
R = (4,) * 4
SITES = tuple(itertools.product(range(N), repeat=4))
INTERIOR = set(SITES)
I = np.eye(3)
ZERO = np.zeros((4, 3))
Q = np.array([[0, -1j], [1j, 0]])
Y = np.array([[0, 1], [1, 0]])
Z = np.diag([1, -1])
GAMMA = (np.kron(Y, Y), np.kron(Y, Q), np.kron(Y, Z), np.kron(Q, np.eye(2)))
P = {(i, s): (np.eye(4) - s * GAMMA[i]) / 2 for i in range(4) for s in (-1, 1)}

def step(x, i, s):
    return tuple(a + (s if j == i else 0) for j, a in enumerate(x))

def path(x, y):
    for i, b in enumerate(y):
        while x[i] != b:
            z = step(x, i, 1 if b > x[i] else -1)
            yield x, z
            x = z

def transport(edge, x, y):
    out = I.copy()
    for u, v in path(x, y):
        out = out @ edge(u, v)
    return out

def average_cell_paths(edge, c, x):
    # All shortest paths, not just the analytic center gauge path.
    delta = tuple(b - a for a,b in zip(c,x))
    assert all(abs(d)<=1 for d in delta)
    forward = np.zeros((3,3),complex)
    reverse = np.zeros((3,3),complex)
    count = 0
    for axes in itertools.permutations(i for i,d in enumerate(delta) if d):
        count += 1
        pos, fwd, rev = c, I, I
        for i in axes:
            v = step(pos, i, delta[i])
            fwd = fwd @ edge(pos,v)
            rev = edge(v,pos) @ rev
            pos = v
        assert pos == x
        forward += fwd
        reverse += rev
    return forward/count, reverse/count

def perm_rotation(x):
    a, b, c, d = x
    r = np.array([[0, 1, 0],[0, 0, 1],[1, 0, 0]])
    return np.linalg.matrix_power(r, (a + 2*b + c) % 3) @ np.diag([(-1.)**a, (-1.)**d, (-1.)**(a+d)])

def rotation(theta):
    c, s = np.cos(theta), np.sin(theta)
    return np.array([[c, -s, 0.], [s, c, 0.], [0., 0., 1.]])

def maxnorm(a):
    return np.linalg.norm(a, ord=2, axis=(-2, -1)).max()

def main():
    pos = [(x, i, step(x, i, 1)) for x in SITES for i in range(4) if x[i] < N-1]
    boundary = [(x, i, s, step(x, i, s)) for x in SITES for i in range(4) for s in (-1, 1)
                if not 0 <= x[i]+s < N]
    assert len(pos) == 23328 and len(boundary) == len({y for x,i,s,y in boundary}) == 5832
    swaps = [sum(abs(x[j]-R[j]) for j in range(i+1,4)) for x,i,y in pos]
    assert max(swaps) == 12
    allsites = INTERIOR | {y for x,i,s,y in boundary}
    g0 = {x: perm_rotation(x) for x in allsites}
    edges = [(x,y) for x,i,y in pos] + [(x,y) for x,i,s,y in boundary]
    plaquettes = [(x,i,j) for x in SITES for i in range(4) for j in range(i+1,4)
                  if x[i] < N-1 and x[j] < N-1]
    assert len(plaquettes) == 31104
    gap = 4*(1 - math.cos(math.pi / 10))
    assert gap > 0.19 and gap-1/108 > 0.1865
    print(f"edges={len(pos)} collar={len(boundary)} plaquettes={len(plaquettes)} max_swaps={max(swaps)}")
    print(f"analytic gap at m=0={gap:.12f}; lower bound at m=-1/108={gap-1/108:.12f}")
    for tiny, marked in ((0., False), (6e-11, False), (6e-11, True)):
        dictionary = {}
        for x,y in edges:
            i, = (i for i in range(4) if x[i] != y[i])
            # Coordinate dependence makes genuine nonzero curvature.
            base = rotation(tiny*x[1]) if i == 0 else I
            if y[i] < x[i]:
                base = base.T
            u = g0[x].T @ base @ g0[y]
            dictionary[x,y] = u
            dictionary[y,x] = u.T
        edge = lambda x,y: dictionary[x,y]
        defects = []
        for x,i,j in plaquettes:
            a,b = step(x,i,1),step(x,j,1)
            c = step(a,j,1)
            defects.append(edge(x,a)@edge(a,c)@edge(c,b)@edge(b,x)-I)
        delta = maxnorm(defects)
        g = {x:transport(edge,R,x) for x in SITES}
        g.update({y:g[x]@edge(x,y) for x,i,s,y in boundary})
        actual = maxnorm([g[x]@edge(x,y)@g[y].T-I for x,i,y in pos])
        crossing = maxnorm([g[x]@edge(x,y)@g[y].T-I for x,i,s,y in boundary])
        raw = maxnorm([u-I for u in dictionary.values()])
        assert raw > 1.5
        assert actual <= 12*delta+1e-14 and delta <= 8e-10 and crossing <= 1e-14
        assert (delta > 0) == (tiny > 0)
        if tiny: assert actual > 0
        if marked:
            x, y = (4, 4, 4, 4), (5, 4, 4, 4)
            # Stress-sized noncommuting complex marks exercise the algebra,
            # deliberately NOT the analytic radius for the norm certificate.
            a = np.roll(rotation(0.012+0.016j), 1, axis=(0,1))
            b = rotation(-0.021+0.009j)
            reverse_order_error = maxnorm(a@b-b@a)
            assert reverse_order_error > 1e-4
            u = a @ b @ edge(x,y)
            dictionary[x,y], dictionary[y,x] = u, np.linalg.inv(u)
            assert maxnorm(u@u.conj().T-I) > 1e-3
            print(f"ordered complex mark stress: order-gap={reverse_order_error:.6g}")
        # Explicitly compare compression, Q Gram and one-hop boundary maps
        # in two different frames. This validates the implemented convention.
        rng = np.random.default_rng(160)
        f = dict(zip(SITES, rng.normal(size=(len(SITES),4,3)) + 1j*rng.normal(size=(len(SITES),4,3))))
        h = {x:f[x] @ g[x].T for x in SITES}
        transformed = lambda x,y: g[x] @ edge(x,y) @ g[y].T
        def maps(u, psi):
            centers = {x: tuple((a//3)*3+1 for a in x) for x in SITES}
            moved = {x:average_cell_paths(u,centers[x],x) for x in SITES}
            coarse = {c: np.zeros((4,3),complex) for c in set(centers.values())}
            for x in SITES:
                coarse[centers[x]] += psi[x] @ moved[x][0].T / 9
            if marked:
                gap = max(maxnorm(b-np.linalg.inv(a)) for a,b in moved.values())
                assert gap > 1e-5
            inside = {}
            for x in SITES:
                z = 4*psi[x] + coarse[centers[x]] @ moved[x][1].T/9
                for i in range(4):
                    for s in (-1,1):
                        y = step(x,i,s)
                        if y in INTERIOR:
                            z -= P[i,-s] @ psi[y] @ u(x,y).T
                inside[x] = z
            outside = {y: P[i,s] @ psi[x] @ u(y,x).T for x,i,s,y in boundary}
            return inside, outside
        original = maps(edge,f)
        other = maps(transformed,h)
        cov = max(np.max(np.abs(new[x]-old[x]@g[x].T))
                  for old,new in zip(original,other) for x in old)
        assert cov < 1e-12
        print(f"tiny={tiny:.1e} marked={int(marked)} raw={raw:.6g} plaquette={delta:.6g} flattened={actual:.6g} "
              f"collar={crossing:.3g} covariance_error={cov:.3g}")
if __name__ == '__main__':
    main()
