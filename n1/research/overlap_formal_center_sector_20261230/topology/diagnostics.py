"""Exact topology and finite diagnostics for #1655. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O or -OO.")

AXES = range(4)
PAIRS = tuple(combinations(AXES, 2))
BITS = tuple(product((0, 1), repeat=6))


def parity(b):
    a, c, d, e, f, g = b
    return (a*g - c*f + d*e) % 2


def entries(v):
    while v:
        bit = v & -v
        yield bit.bit_length() - 1
        v ^= bit


def apply(columns, v):
    result = 0
    for i in entries(v):
        result ^= columns[i]
    return result


def reduce_vector(pivots, v):
    while v and (d := v.bit_length()) in pivots:
        v ^= pivots[d]
    return v


def span(vectors):
    pivots = {}
    for v in vectors:
        if w := reduce_vector(pivots, v):
            pivots[w.bit_length()] = w
    return pivots


def advance(x, i, n):
    return x[:i] + ((x[i]+1) % n,) + x[i+1:]


def complex_matrices(n):
    """Boundary matrices as bit columns, coboundaries as their transposes."""
    sites = list(product(range(n), repeat=4))
    cells = [[(x, axes) for x in sites for axes in combinations(AXES, k)]
             for k in range(5)]
    boundary, coboundary = [], []
    for old, new in zip(cells, cells[1:]):
        index = {cell: i for i, cell in enumerate(old)}
        bd, db = [], [0] * len(old)
        for j, (x, axes) in enumerate(new):
            v = 0
            for i in axes:
                face = tuple(a for a in axes if a != i)
                for y in (x, advance(x, i, n)):
                    v ^= 1 << index[y, face]
            for f in entries(v):
                db[f] |= 1 << j
            bd.append(v)
        boundary.append(bd)
        coboundary.append(db)
    return cells, boundary, coboundary


def haar_plane(faces, n):
    """Contract oriented fundamental indices using Haar second moments."""
    # Each face has four corner indices for its positive cyclic trace.
    # An inverse edge uses complex conjugation and swapped matrix indices.
    parent = list(range(4*len(faces)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    pos, neg = {}, {}
    for k, (x, (i, j)) in enumerate(faces):
        a, b, c, d = range(4*k, 4*k+4)
        pos[x, i] = a, b
        pos[advance(x, i, n), j] = b, c
        neg[advance(x, j, n), i] = d, c
        neg[x, j] = a, d
    assert len(pos) == 2*n*n and pos.keys() == neg.keys()
    for edge in pos:
        for u, v in zip(pos[edge], neg[edge]):
            parent[root(u)] = root(v)
    loops = len({root(i) for i in range(len(parent))})
    assert loops == n*n
    return Fraction(2**loops, 2**(len(pos)+len(faces)))


def cubic(n):
    cells, bd, db = complex_matrices(n)
    volume, area = n**4, n**2
    assert list(map(len, cells)) == [a*volume for a in (1, 4, 6, 4, 1)]
    for i in range(3):
        assert all(not apply(db[i+1], col) for col in db[i])
        assert all(not apply(bd[i], col) for col in bd[i+1])
    images = list(map(span, db))
    ranks = list(map(len, images))
    assert ranks == [len(span(m)) for m in bd]
    betti = [len(cells[k])-r-s for k, (r, s) in
             enumerate(zip([0]+ranks, ranks+[0]))]
    assert betti == [1, 4, 6, 4, 1]

    for k in (1, 2):
        reps, cycles = [], []
        for axes in combinations(AXES, k):
            # Dual sheets fix the active coordinates. Coordinate tori
            # instead vary them at fixed spectator coordinates.
            sheets, tori = defaultdict(int), defaultdict(int)
            for j, (x, dirs) in enumerate(cells[k]):
                if dirs == axes:
                    sheets[tuple(x[a] for a in axes)] |= 1 << j
                    tori[tuple(x[a] for a in AXES if a not in axes)] |= 1 << j
            assert len(sheets) == n**k and len(tori) == n**(4-k)
            rep = sheets[(n-1,)*k]
            reps.append(rep)
            for sheet in sheets.values():
                assert not apply(db[k], sheet)
                assert not reduce_vector(images[k-1], sheet ^ rep)
            for torus in tori.values():
                assert not apply(bd[k-1], torus)
                assert all((torus & s).bit_count() == 1 for s in sheets.values())
                if k == 2:
                    faces = [cells[k][j] for j in entries(torus)]
                    assert haar_plane(faces, n) == Fraction(1, 4**area)
            cycles.append(list(tori.values()))
            # Prove by rank that the only cycles in one orientation are
            # disjoint unions of the coordinate tori.
            restricted = [bd[k-1][j] for t in tori.values() for j in entries(t)]
            assert len(restricted)-len(span(restricted)) == len(tori)
        assert len(span(db[k-1]+reps)) == len(cells[k])-ranks[k]
        for bits in product((0, 1), repeat=len(reps)):
            rep = sum(r*b for r, b in zip(reps, bits))  # disjoint orientations
            assert not apply(db[k], rep)
            assert bool(reduce_vector(images[k-1], rep)) == any(bits)
            for bit, parallels in zip(bits, cycles):
                assert all((c & rep).bit_count() % 2 == bit for c in parallels)

    # Synthetic Haar models, not the physical W_beta. Separate single-
    # orientation probes at t=1/2, then the isotropic leading difference.
    z = [(1+(-1)**b * Fraction(1, 8**area))**area for b in (0, 1)]
    assert z[0] > z[1] > 0
    probes = set()
    t = Fraction(1, 2**(6*volume+2*area))
    for bits in BITS:
        probes.add(tuple(z[b] for b in bits))
        coeff = Fraction(2*area*sum(bits), 4**area)
        if any(bits):
            # Divide the tail bound by t^area before comparing.
            assert coeff > 2**(6*volume+1)*t
    assert len(probes) == 64
    return dict(side=n, ranks=ranks, betti=betti, holonomies=16, fluxes=len(probes),
                planes=6*area, haar_plane=str(Fraction(1, 4**area)),
                isotropic_difference_per_bit=str(Fraction(2*area, 4**area)),
                unequal_at_inverse_power_of_two=6*volume+2*area)


# The 24 unit Hurwitz quaternions in SU(2), scaled by two.
# i,j,k correspond to -i times the three Pauli matrices.
BASIS = tuple(tuple(2*int(i == j) for j in AXES) for i in AXES)
ONE = BASIS[0]


def minus(q):
    return tuple(-x for x in q)


def pauli(q):
    # Entries of twice the defining SU(2) matrix as Gaussian integers.
    a, b, c, d = q
    return (((a, -d), (-c, -b)), ((c, -b), (a, d)))


def check_matrix_product(q, p, r):
    a, b, c = pauli(q), pauli(p), pauli(r)
    for i, j in product((0, 1), repeat=2):
        real = imag = 0
        for k in (0, 1):
            u, v = a[i][k]
            w, x = b[k][j]
            real += u*w - v*x
            imag += u*x + v*w
        assert (real, imag) == (2*c[i][j][0], 2*c[i][j][1])


def inv(q):
    a, b, c, d = q
    return a, -b, -c, -d


def mul(q, p):
    a, b, c, d = q
    w, x, y, z = p
    v = (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y+c*w+d*x-b*z, a*z+d*w+b*y-c*x)
    assert all(a % 2 == 0 for a in v)
    return tuple(a//2 for a in v)


def adj(q):
    # columns on the three Pauli axes, scaled by two
    return tuple(mul(mul(q, i), inv(q)) for i in BASIS[1:])


def face(a, b, c, d):
    return mul(mul(a, b), inv(mul(d, c)))


def orientation():
    group = BASIS + tuple(map(minus, BASIS)) + tuple(product((-1, 1), repeat=4))
    assert len(set(group)) == 24
    assert any(adj(g)[0] not in (BASIS[1], minus(BASIS[1])) for g in group)
    for q in group:
        assert sum(c*c for c in q) == 4
        assert mul(q, inv(q)) == mul(inv(q), q) == ONE
        assert inv(minus(q)) == minus(inv(q))
        assert adj(minus(q)) == adj(q) and adj(inv(minus(q))) == adj(inv(q))
        for seam in (1, -1):
            # Real forward/backward adjoint hops across any of the four seams.
            for a, b in product(range(3), repeat=2):
                assert seam*adj(q)[a][b+1] == seam*adj(inv(minus(q)))[b][a+1]
        assert {p for p in group if adj(p) == adj(q)} == {q, minus(q)}
        for p in group:
            r = mul(q, p)
            check_matrix_product(q, p, r)
            assert r in group and inv(r) == mul(inv(p), inv(q))
            assert mul(minus(q), p) == mul(q, minus(p)) == minus(r)
    # Explicitly test all 16 sign choices on every oriented quadruple,
    # using only the group table, including both reversed edges.
    idx = {q: j for j, q in enumerate(group)}
    neg = [idx[minus(q)] for q in group]
    tab = [[idx[mul(q, p)] for p in group] for q in group]
    rev = [idx[inv(q)] for q in group]
    full = range(len(group))
    tests = 0
    for signs in product((0, 1), repeat=4):
        a, b, c, d = [neg if s else full for s in signs]
        correct = neg if sum(signs) % 2 else full
        for i, j in product(full, repeat=2):
            row, changed = tab[tab[i][j]], tab[tab[a[i]][b[j]]]
            for k, l in product(full, repeat=2):
                assert row[rev[tab[l][k]]] == correct[changed[rev[tab[d[l]][c[k]]]]]
                tests += 1
    assert tests == 16*24**4
    return dict(group_order=24, oriented_sign_checks=tests)


def binary_rows(bits):
    rows = [0]*4
    for (i, j), b in zip(PAIRS, bits):
        rows[i] |= b << j
        rows[j] |= b << i
    return rows


def nullity_at_two(hol):
    # Full four-spin blocks of D=(1+chir sign H)/2 for each color.
    # N=2, periodic momenta 0,pi and AP momenta +/-pi/2.
    shifts = [adj(q) for q in hol]
    zeros = dimension = 0
    for color, unit in enumerate(BASIS[1:]):
        assert all(m[color] in (unit, minus(unit)) for m in shifts)
        # The physical AP sign cancels precisely the negative adjoint entries.
        cosines = [(1, -1) if m[color] == minus(unit) else (0, 0) for m in shifts]
        for v in product(*cosines):
            w = -1 + sum(1-c for c in v)
            r2 = w*w + sum(1-c*c for c in v)
            assert r2 >= 1
            # (1+w/sqrt(r2))/2 = 0 by an exact integer test.
            zeros += 4*int(w < 0 and w*w == r2)
            dimension += 4
    assert dimension == 192
    return zeros


def flat():
    observed = defaultdict(Counter)
    for hol in product(BASIS, repeat=4):
        plaquettes = [face(hol[i], hol[j], hol[i], hol[j]) for i, j in PAIRS]
        assert all(q in (ONE, minus(ONE)) for q in plaquettes)
        label = tuple(int(q == minus(ONE)) for q in plaquettes)
        observed[label][nullity_at_two(hol)] += 1
    assert observed[(0,)*6] == {0: 43, 8: 3}
    counts = Counter()
    zero_labels = []
    for bits in BITS:
        pivots = span(binary_rows(bits))
        rank = len(pivots)
        assert parity(bits) == int(rank == 4)
        counts[rank] += 1
        if rank == 4:
            assert bits not in observed
        if rank == 2:
            q = 4 if not reduce_vector(pivots, 0b1111) else 0
            assert observed[bits] == {q: 6}
            if q:
                zero_labels.append("".join(map(str, bits)))
    assert counts == {0: 1, 2: 35, 4: 28} and len(zero_labels) == 7
    return dict(rank_counts=dict(counts), even=36, odd=28,
                rank_two_nullity_four=zero_labels, rank_two_invertible=28,
                trivial_flux_nullity_counts=dict(observed[(0,)*6]),
                wrap_tuples_mod_center=sum(sum(v.values()) for v in observed.values()))


if __name__ == "__main__":
    print(json.dumps(dict(complexes=[cubic(2), cubic(4)], lift=orientation(),
                          flat=flat()), sort_keys=True, indent=2))
