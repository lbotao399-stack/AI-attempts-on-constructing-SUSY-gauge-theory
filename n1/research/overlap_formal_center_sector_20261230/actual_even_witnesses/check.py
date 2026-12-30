"""Exact independent finite checks for the Pauli wrap construction.

Run python3 -I -B check.py with SymPy 1.14.0. Coordinates and bits are
printed in axis order 1234 and plane order 12,13,14,23,24,34. All link
and Fourier fixtures are on the side-two torus. A failed witness here
concerns the displayed family only. No integral, asymptotic gap,
flux-residue law or partition equality is inferred from these fixtures.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
import sympy as sp


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def equal(a, b, detail):
    if a != b:
        raise AssertionError((detail, a, b))


def bits(v):
    return ''.join(map(str, v))


def flag(b):
    return 1 - 2 * b


axis = range(4)
planes = list(combinations(axis, 2))
sites = list(product((0, 1), repeat=4))
vectors = [tuple(1 if i == j else 0 for j in axis) for i in axis]
slots = {x: j for j, x in enumerate(sites)}
bonds = list(product(sites, axis))
bond_id = {e: j for j, e in enumerate(bonds)}
faces = list(product(sites, planes))
face_id = {p: j for j, p in enumerate(faces)}
im = sp.I
eye = sp.eye
sigma = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -im], [im, 0]]), sp.diag(1, -1)]
kron = sp.kronecker_product
gammas = [kron(sigma[1], g) for g in sigma] + [kron(sigma[0], eye(2))]
grading = kron(sigma[2], eye(2))
charge = -kron(eye(2), im*sigma[1])*grading


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def step(x, i):
    return plus(x, vectors[i])


def spin_and_charge():
    equal(sp.prod(gammas), grading, "oriented Clifford product")
    for i, g in enumerate(gammas):
        equal(g.H, g, "Hermitian gamma")
        equal(g.T * charge, -charge * g, "charge conjugation")
        for j, h in enumerate(gammas):
            equal(g*h+h*g, 2*int(i == j)*eye(4), "Clifford")
    equal(charge.T, -charge, "skew charge")
    equal(charge.H*charge, eye(4), "unitary charge")
    # At mass one the single Pfaffian uses increasing site, spin, color.
    local = kron(charge, eye(3))
    remaining = list(range(12))
    orientation = 1
    while remaining:
        i = remaining.pop(0)
        partners = [j for j in remaining if local[i, j]]
        equal(len(partners), 1, "unique charge mate")
        j = partners[0]
        orientation *= (-1)**remaining.index(j) * local[i, j]
        remaining.remove(j)
    equal(orientation, -1, "one-site orientation")
    equal(orientation**len(sites), 1, "side-two orientation")

    # Universal four-spin symbol, before substituting the mesh. Here
    # a + i slash(v) has determinant (a^2+v.v)^2. The common scalar
    # factor for one oriented Majorana quartet is fixed by mass one.
    a, b, w, t, m = sp.symbols("a b w t m", real=True)
    v = sp.symbols("v0:4", real=True)
    slash = sum((r*g for r, g in zip(v, gammas)), sp.zeros(4))
    det = (a*eye(4)+im*slash).det(method="berkowitz")
    equal(sp.expand(det-(a*a+sum(r*r for r in v))**2), 0, "spin determinant")
    # 2w D_m = (w(1+m) + b(1-m))I + i(1-m) slash(v).
    # t=v.v, w^2=b^2+t. The quadratic is left in factored form.
    scalar = (w*(1+m)+b*(1-m))**2 + (1-m)**2*t
    q = (w+b)/(2*w)
    prefactor = q+(1-q)*m**2
    equal(sp.cancel(scalar.subs(t, w**2-b**2)-(2*w)**2*prefactor), 0,
          "half-overlap mass scale")
    equal(prefactor.subs(m, 1), 1, "oriented sign")
    equal(prefactor.subs(m, 0), q, "massless factor")


def meshes():
    """Explicit S_i[x,x+e_i], F[x,k], and all 256 Wilson spin blocks."""
    by_mask = {}
    for ap in sites:
        # AP phases are +i,-i. Periodic phases are +1,-1.
        phase = {k: tuple(im**(s+2*j) for s, j in zip(ap, k)) for k in sites}
        F = sp.Matrix(16, 16, lambda x, k: sp.prod(
            phase[sites[k]][i]**sites[x][i] for i in axis)/4)
        check(not F.has(sp.Float), "inexact Fourier entry")
        equal(F.H*F, eye(16), "Fourier unitarity")
        for x in sites:
            gauge = (-im)**sum(x[i] for i in axis if not ap[i])
            for k in sites:
                original = im**sum(x[i]*(1+2*k[i]) for i in axis)/4
                equal(gauge*original, F[slots[x], slots[k]], "periodic phase correction")
        for i in axis:
            S = sp.zeros(16)
            for x in sites:
                S[slots[x], slots[step(x, i)]] = flag(x[i]*ap[i])
            equal(S*S, flag(ap[i])*eye(16), "wrap holonomy")
            lam = sp.diag(*(phase[k][i] for k in sites))
            equal(S*F, F*lam, "forward unit shift")
            equal(S.H*F, F*lam.H, "backward unit shift")

        factors = Counter()
        for k, roots in phase.items():
            # The signed sparse shift and its adjoint give these exact
            # Wilson coefficients without a continuum approximation.
            b = int(3-sum(sp.re(z) for z in roots))
            v = [int(sp.im(z)) for z in roots]
            t = sum(r*r for r in v)
            W = b*b+t
            h0 = b*eye(4)+im*sum((u*g for u, g in zip(v, gammas)), sp.zeros(4))
            H = grading*h0
            equal(H, H.H, "Hermitian Wilson symbol")
            equal((H*H).expand(), W*eye(4), "squared Wilson symbol")
            check(W > 0, "undefined polarity")
            # Transposition sends k to the mode with conjugate phases.
            equal(phase[plus(k, ap)], tuple(sp.conjugate(z) for z in roots),
                  "opposite momentum")
            equal((h0.T*charge).expand(), (charge*h0.H).expand(), "paired charge skewness")
            # q=(sqrt(W)+b)/(2sqrt(W)) is zero exactly in this case.
            zero = t == 0 and b < 0
            equal(zero, all(z == 1 for z in roots), "no extra corner zeros")
            if zero:
                equal(h0, -eye(4), "complete spin kernel")
            factors[b, t] += 1
        equal(sum(factors.values()), 16, "full mesh")
        equal(factors[-1, 0], int(not any(ap)), "single resonant momentum")
        by_mask[ap] = factors
    return by_mask


def mass_shapes(mesh):
    """Check a four-spin representative for each distinct (b,v.v).

    The preceding symbolic determinant identity covers every direction
    of v, including the remaining sign choices in each class.
    """
    shapes = set().union(*(set(c) for c in mesh.values()))
    m = sp.Symbol("m")
    for b, t in sorted(shapes):
        H0 = b*eye(4)+im*sum(gammas[:t], sp.zeros(4))
        w = sp.sqrt(b*b+t)
        D = (eye(4)+H0/w)/2
        q = (1+b/w)/2
        equal((D.H*D-q*eye(4)).expand(), sp.zeros(4), "squared singular values")
        check(q.is_nonnegative and (1-q).is_nonnegative, "unit interval")
        equal(q == 0, b == -1 and t == 0, "zero endpoint")
        equal(q == 1, b > 0 and t == 0, "one endpoint")
        # char_D(x) = sum_j c_j x^(4-j). Homogenizing with arguments
        # (-m,1-m) gives det(mI+(1-m)D), valid at m=1 as well.
        coeffs = D.berkowitz()[-1]
        det = sum(c*(-m)**(4-j)*(1-m)**j for j, c in enumerate(coeffs))
        equal(sp.expand(det-(q+(1-q)*m**2)**2), 0, "actual spin pencil determinant")
    return len(shapes)


def pauli_table():
    """Construct the eight signed SU(2) lifts, then tabulate exact products."""
    basis = [-im*g/2 for g in sigma]
    group = [(im*sigma[1])**a * (im*sigma[0])**b for a, b in product((0, 1), repeat=2)]
    group += [-g for g in group]
    index = {tuple(g): k for k, g in enumerate(group)}
    equal(len(index), 8, "eight distinct lifts")
    mul = [[index[tuple(g*h)] for h in group] for g in group]
    inv = [index[tuple(g.H)] for g in group]
    characters = []
    for k, g in enumerate(group):
        equal(g.H*g, eye(2), "unitary holonomy")
        equal(g.det(), 1, "special unitary holonomy")
        equal(index[tuple(-g)], k ^ 4, "central lift")
        A = sp.Matrix(3, 3, lambda i, j: -2*sp.trace(basis[i]*g*basis[j]*g.H))
        a, b = (k >> 1) & 1, k & 1
        equal(A, sp.diag(flag(a), flag(b), flag(a ^ b)), "physical Pauli characters")
        characters.append(tuple(A.diagonal()))
    equal(characters[:4], characters[4:], "center invisibility")
    return mul, inv, characters


def packed(indices):
    mask = 0
    for i in indices:
        mask ^= 1 << i
    return mask


def parity(row, vector):
    return (row & vector).bit_count() % 2


def linear(rows, vector):
    return packed(i for i, row in enumerate(rows) if parity(row, vector))


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def face_path(x, i, j):
    # Positive stored bonds for +i,+j,-i,-j, in path order.
    return (bond_id[x, i], bond_id[step(x, i), j],
            bond_id[step(x, j), i], bond_id[x, j])


paths = [face_path(x, *ij) for x, ij in faces]
reverse_paths = [face_path(x, j, i) for x, (i, j) in faces]
curl = [packed(path) for path in paths]
sections = [[packed(f for f, (x, pl) in enumerate(faces)
                    if pl == ij and tuple(x[i] for i in axis if i not in ij) == ref)
             for ref in product((0, 1), repeat=2)] for ij in planes]


def periods(face_mask):
    result = []
    for parallel in sections:
        slices = {parity(p, face_mask) for p in parallel}
        equal(len(slices), 1, "translation of the measuring plane")
        result.append(slices.pop())
    return tuple(result)


def wraps(label):
    return packed(j for j, (x, (p, q)) in enumerate(faces)
                  if label[planes.index((p, q))] and x[p] and x[q])


def cochains():
    # Audit every generator rather than sampling the 2^64 bond signs.
    d0 = [packed([slots[x], slots[step(x, i)]]) for x, i in bonds]
    d2 = []
    for x, triple in product(sites, combinations(axis, 3)):
        boundary = []
        for i in triple:
            face = tuple(j for j in triple if j != i)
            boundary.extend([face_id[x, face], face_id[step(x, i), face]])
        d2.append(packed(boundary))
    exact = [linear(curl, 1 << j) for j in range(64)]
    for j in range(16):
        equal(linear(curl, linear(d0, 1 << j)), 0, "site sign")
    for d in exact:
        equal(d.bit_count(), 6, "one flipped positive bond")
        equal(linear(d2, d), 0, "boundary squared")
        equal(periods(d), (0,)*6, "coboundary periods")
    labels = []
    for b in product((0, 1), repeat=6):
        sheet = wraps(b)
        equal(linear(d2, sheet), 0, "canonical closure")
        equal(periods(sheet), b, "all six periods")
        labels.append(sheet)
    dims = [rank(d0), rank(curl), rank(d2)]
    equal(dims, [15, 45, 45], "ranks over F2")
    equal(rank(exact + labels), 96-dims[2], "complete closed face space")
    winding = [packed(j for j, (x, i) in enumerate(bonds) if i == a and x[i]) for a in axis]
    gradients = [linear(d0, 1 << j) for j in range(16)]
    equal(rank(gradients+winding), 64-dims[1], "closed bond signs")
    for i, z in enumerate(winding):
        equal(linear(curl, z), 0, "winding sign has zero coboundary")
        for j in axis:
            loop = packed([bond_id[sites[0], j], bond_id[vectors[j], j]])
            equal(parity(loop, z), int(i == j), "fundamental winding sign")
    return dims, winding


def wedge(a, b):
    return tuple((a[i]*b[j]) ^ (a[j]*b[i]) for i, j in planes)


def flux_parity(b):
    return (b[0]*b[5] - b[1]*b[4] + b[2]*b[3]) % 2


def enumerate_fields(by_mask, tables, winding):
    mul, inv, adj = tables

    def read(field, these_paths):
        # Each element is an index into the matrix-derived quaternion table.
        result = []
        for a, b, c, d in these_paths:
            q = mul[mul[field[a]][field[b]]][mul[inv[field[c]]][inv[field[d]]]]
            check(q in (0, 4), "noncentral face")
            result.append(q//4)
        return packed(i for i, y in enumerate(result) if y)

    reps = {}
    fibers = defaultdict(list)
    nonzero = set()
    for a, b in product(sites, repeat=2):
        hol = [2*i+j for i, j in zip(a, b)]
        links = [hol[i] if x[i] else 0 for x, i in bonds]
        B = read(links, paths)
        equal(read(links, reverse_paths), B, "opposite oriented face")
        label = periods(B)
        equal(label, wedge(a, b), "projective commutators")
        equal(B ^ wraps(label), 0, "each corrected face equals +I")
        reps.setdefault(label, links)

        # Read all three colors from actual links, with the physical AP
        # factor applied once per outgoing wrap in each of the four axes.
        masks = []
        factors = Counter()
        for color in range(3):
            mask = tuple(int(adj[q][color] == 1) for q in hol)
            for edge, (x, i) in enumerate(bonds):
                equal(flag(x[i])*adj[links[edge]][color], flag(x[i]*mask[i]),
                      "color reduction of the signed shift")
            masks.append(mask)
            factors.update(by_mask[mask])
        equal(masks, [plus((1,)*4, c) for c in (a, b, plus(a, b))], "combined characters")
        equal(4*sum(factors.values()), 192, "site-spin-color count")
        nullity = 4*factors[-1, 0]
        # A zero block contributes m^2 to the single Pfaffian, not m^4.
        # Other blocks contribute q+(1-q)m^2 with q>0. At m=1 every
        # block contributes 1 in the orientation checked above.
        fibers[label].append((nullity, tuple(sorted(factors.items()))))
        if not any(label):
            continue
        nonzero.add(label)
        equal(nullity, 4*int((1,)*4 in [a, b, plus(a, b)]), "all-periodic character")
        if a == (0, 1, 0, 0) and b == (1, 0, 0, 0):
            equal(list(map(bits, masks)), ["1011", "0111", "0011"], "single-period anchor")
        if a == (0, 0, 1, 1) and b == (1, 1, 0, 0):
            equal(nullity, 4, "double-pair anchor")
            check(not any(by_mask[c][-1, 0] for c in [a, b, plus(a, b)]),
                  "omitting AP must incorrectly remove the obstruction")

    all_labels = set(product((0, 1), repeat=6))
    odd = {b for b in all_labels if flux_parity(b)}
    trivial = (0,)*6
    equal(len(odd), 28, "odd labels")
    equal(nonzero, all_labels - odd - {trivial}, "all nonzero even labels")
    equal(len(fibers[trivial]), 46, "dependent pairs")
    good, obstructed = [], []
    for b in sorted(nonzero):
        equal(len(fibers[b]), 6, "ordered decompositions")
        equal(len(set(fibers[b])), 1, "same polynomial within the six Pauli decompositions")
        n = fibers[b][0][0]
        check(n in (0, 4), "unexpected nullity")
        factors = dict(fibers[b][0][1])
        at_one = sum(c for (r, t), c in factors.items() if t == 0 and r > 0)
        degree = 2*(48-at_one)
        equal((n//2, degree), (2, 66) if n else (0, 96), "Pfaffian order and degree")
        (obstructed if n else good).append(bits(b))
    equal((len(good), len(obstructed)), (28, 7), "Pauli classification")
    equal(set(obstructed), {bits(wedge((1,)*4, c)) for c in sites[1:-1]},
          "obstructions as nontrivial binary cuts")
    # Different holonomies can give distinct spectra in the *same* flux.
    equal({n for n, _ in fibers[trivial]}, {0, 8}, "trivial flux needs holonomy data")

    signs = [1 << j for j in range(64)] + winding + [0xD730_A22B_B572_9211]
    for label, links in reps.items():
        for z in signs:
            changed = [q ^ (4*((z >> j) & 1)) for j, q in enumerate(links)]
            equal([adj[q] for q in changed], [adj[q] for q in links], "unchanged adjoint hops")
            delta = linear(curl, z)
            new_faces = read(changed, paths)
            equal(new_faces ^ wraps(label), delta, "uncorrected face signs")
            equal(new_faces ^ (wraps(label) ^ delta), 0, "transported face signs")
            equal(periods(new_faces), label, "unchanged flux")
            for i, wind in enumerate(winding):
                if z == wind:
                    x = sites[0]
                    a, b = bond_id[x, i], bond_id[step(x, i), i]
                    equal(mul[changed[a]][changed[b]], mul[links[a]][links[b]] ^ 4,
                          "winding holonomy changed by center")
    return {"odd_labels_outside_family": len(odd), "dependent_pairs": len(fibers[trivial]),
            "nonzero_even_decompositions": sum(len(fibers[b]) for b in nonzero),
            "nonzero_even_nullity_zero": good, "nonzero_even_nullity_four": obstructed,
            "compensated_lift_checks": len(reps)*len(signs)}


if __name__ == "__main__":
    spin_and_charge()
    mesh = meshes()
    distinct = mass_shapes(mesh)
    ranks, winds = cochains()
    report = enumerate_fields(mesh, pauli_table(), winds)
    report.update({"side": 2, "sympy": sp.__version__, "plane_order": "12 13 14 23 24 34",
                   "binary_ranks_d0_d1_d2": ranks, "meshes": len(mesh),
                   "wilson_blocks": sum(sum(c.values()) for c in mesh.values()),
                   "spin_pencil_shapes": distinct, "charge_pf": 1,
                   "nonzero_even_pf_order_degree_by_nullity": {"0": [0, 96], "4": [2, 66]},
                   "trivial_flux_nullities": [0, 8]})
    print(json.dumps(report, sort_keys=True, indent=2))
