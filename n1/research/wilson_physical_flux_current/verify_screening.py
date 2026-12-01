"""Finite checks for charge-preserving spin replacement and thermal gap compression."""
from collections import Counter
from itertools import product

import numpy as np


def singlets(legs):
    """SU(2) tensor multiplicities accumulated in doubled-spin units."""
    counts = {0: 1}
    for spin in legs:
        following = Counter()
        for prior, mult in counts.items():
            for total in range(abs(prior-spin), prior+spin+1, 2):
                following[total] += mult
        counts = following
    return counts.get(0, 0)


def tile_geometry():
    for n in range(8, 16):
        sides = [2]*(n//2)
        sides[-1] += n % 2
        indices = [i for i, size in enumerate(sides) for _ in range(size)]
        def tile(site):
            return tuple(indices[x] for x in site)
        def neighbor(site, axis, step, period):
            return tuple((x+step) % period if i == axis else x for i, x in enumerate(site))
        vertices = list(product(range(n), repeat=3))
        bonds = [(site, neighbor(site, i, 1, n)) for site in vertices for i in range(3)]
        for site in vertices:
            internal_degree = sum(tile(site) == tile(neighbor(site, i, step, n))
                                  for i in range(3) for step in (-1, 1))
            assert internal_degree >= 3
        # Disconnected seeds, one bond wrapping around the torus.
        seeds = [((n-1, 0, 0), (0, 0, 0)), ((3, n//2, n//2), (4, n//2, n//2))]
        tiles = {tile(x) for bond in seeds for x in bond}
        old = set()
        for radius in range(3*n):
            inside = {x for x in vertices if tile(x) in tiles}
            internal = {(x, y) for x, y in bonds if x in inside and y in inside}
            boundary = {x for x in inside if any(neighbor(x,i,step,n) not in inside
                        for i in range(3) for step in (-1,1))}
            collar = {(x,y) for x,y in internal if x in boundary or y in boundary}
            assert set(seeds) <= internal and old <= internal and not old & collar
            assert len(tiles) <= 2*len(seeds)*(2*radius+1)**3
            if internal == set(bonds):
                assert not collar
                break
            old = internal
            tiles |= {neighbor(c,i,step,len(sides)) for c in tiles
                      for i in range(3) for step in (-1,1)}
        else:
            raise AssertionError("Tile expansion missed part of the torus")
    print("Disconnected and wrapping seeds: nested costs and interior tiles on spatial periods 8 through 15")


def charge_sectors():
    rng = np.random.default_rng(10324)
    checked = 0
    for valence in range(3, 7):
        for _ in range(75):
            original = [int(x) for x in rng.integers(0, 9, size=valence)]
            available = [q for q in range(sum(original)+1) if singlets(original+[q])]
            q = int(rng.choice(available))
            internal = int(rng.integers(3, valence+1))
            # The common tile value may also be set by another vertex.
            static = int(rng.integers(0,4))
            h = 2*((q+2*static+5)//4+1)
            assert h >= q/2+static+2
            new = [((x % 2)+h if i < internal else x % 2) for i,x in enumerate(original)]
            assert singlets(new+[q]) >= 1
            assert singlets(new+[q, 2*static]) >= 1
            assert singlets(original+[q]) <= np.prod([x+1 for x in original])
            checked += 1
    # Four detached links joining four vertices. Verify the invariant trace
    # against independent weight-zero minus weight-two character extraction.
    for labels in product(range(4), repeat=4):
        for q in ((0,0,0,0), (2,0,2,0), (1,0,1,0)):
            dims = []
            for i in range(4):
                legs = [labels[i-1], labels[i], q[i]]
                weights = Counter(map(sum, product(*(range(-x,x+1,2) for x in legs))))
                dims.append(weights[0]-weights[2])
                assert dims[-1] == singlets(legs)
            assert all(x in (0,1) for x in dims)
    print(f"Clebsch-Gordan singlets in {checked} endpoint replacements and exact four-link charge blocks")


def long_gap_norm():
    rng = np.random.default_rng(29)
    for n in (8, 12, 17):
        b = rng.normal(size=(7,7))
        transfer = b@b.T+np.eye(7)
        transfer /= np.linalg.norm(transfer,2)
        compression = np.zeros_like(transfer)
        compression[:4,:4] = transfer[:4,:4]
        def power(a, d):
            eig, vec = np.linalg.eigh(a)
            return (vec*np.maximum(eig,0)**d)@vec.T
        zn = np.trace(power(transfer,n))
        zp = np.trace(power(compression,n))
        for d in range(1,n):
            p = n/d
            error = np.linalg.norm(np.linalg.svd(power(transfer,d)-power(compression,d),
                                                 compute_uv=False),ord=p)
            if 2*d <= n:
                upper = 2**(1-1/p)*(zn-zp)**(1/p)
            else:
                upper = 4*zn**(1/p)*(1-zp/zn)**(.5/p)
            assert error <= upper+2e-12
    print("Long and short noncommuting spectral compressions checked at all 34 nontrivial gaps")


def repeated_marks():
    rng = np.random.default_rng(10329)
    b = rng.normal(size=(8,8))
    transfer = b@b.T+np.eye(8)
    eig, vec = np.linalg.eigh(transfer)
    root = (vec*np.sqrt(eig))@vec.T
    low = np.diag([1., 1., 1., 1., 0., 0., 0., 0.])
    bad = np.eye(8)-low
    cover = [np.diag([0., 0., 0., 0., 1., 1., 1., 0.]),
             np.diag([0., 0., 0., 0., 0., 0., 1., 1.])]
    def norm(a, order):
        return np.linalg.norm(np.linalg.svd(a,compute_uv=False),ord=order)
    for m in (3, 5, 12, np.inf):
        marked = norm(root@bad@root,m)
        cost = sum(norm(root@p@root,m) for p in cover)
        assert marked <= cost+1e-11
        assert abs(marked-norm(bad@transfer@bad,m)) < 1e-10
        assert abs(marked-norm(bad@root,2*m)**2) < 1e-10
        assert norm(bad@transfer,m) <= np.sqrt(cost*norm(transfer,m))+1e-10
    print("Repeated high-spin projectors, overlapping shell covers and the operator-norm endpoint")


if __name__ == "__main__":
    tile_geometry()
    charge_sectors()
    long_gap_norm()
    repeated_marks()
