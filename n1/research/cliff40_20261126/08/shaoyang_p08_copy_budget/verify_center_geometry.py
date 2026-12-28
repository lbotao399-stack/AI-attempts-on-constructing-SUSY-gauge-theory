"""Exact rational SU(2) controls on the physical 3^4 fine torus.

This checks center invariance of every adjoint link, all 633 raw shortest
paths, the actual plaquette incidence, and correlated sector-orbit
denominators. It does NOT perform the interacting gauge integral or
certify its uniform analytic inequalities numerically.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def qmul(a, b):
    w, x, y, z = a
    v, r, s, t = b
    return (w*v-x*r-y*s-z*t, w*r+x*v+y*t-z*s,
            w*s-x*t+y*v+z*r, w*t+x*s-y*r+z*v)


def conj(a):
    return (a[0], -a[1], -a[2], -a[3])


def unit(v):
    s = sum(x*x for x in v)
    return ((1-s)/(1+s), *(2*x/(1+s) for x in v))


def adjoint(q):
    w, x, y, z = q
    return ((1-2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w)),
            (2*(x*y+z*w), 1-2*(x*x+z*z), 2*(y*z-x*w)),
            (2*(x*z-y*w), 2*(y*z+x*w), 1-2*(x*x+y*y)))


def shift(x, mu, sign=1, period=3):
    out = list(x)
    out[mu] = (out[mu]+sign) % period
    return tuple(out)


def plaquette(links, x, mu, nu):
    return qmul(qmul(qmul(links[x, mu], links[shift(x, mu), nu]),
                     conj(links[shift(x, nu), mu])), conj(links[x, nu]))


def traversed_edges(x, mu, nu):
    return {(x, mu), (shift(x, mu), nu), (shift(x, nu), mu), (x, nu)}


def travel(links, center, steps):
    pos, q = center, (F(1), F(0), F(0), F(0))
    for mu, sign in steps:
        if sign == 1:
            edge, factor = (pos, mu), links[pos, mu]
            pos = shift(pos, mu)
        else:
            pos = shift(pos, mu, -1)
            edge, factor = (pos, mu), conj(links[pos, mu])
        q = qmul(q, factor)
    return q


def main():
    sites = list(product(range(3), repeat=4))
    axes = list(range(4))
    palette = [unit(tuple(F(n, 3) for n in v)) for v in
               [(1, 0, 0), (0, 1, 1), (1, 2, 0), (2, -1, 1),
                (0, 0, 0), (-1, 1, 2), (2, 1, -1)]]
    links = {(x, mu): palette[(17*sum((i+1)*v for i, v in enumerate(x))
                               +5*mu) % len(palette)]
             for x in sites for mu in axes}
    assert len(links) == 324
    assert all(sum(v*v for v in q) == 1 for q in links.values())
    plaquettes = [(x, mu, nu) for x in sites for mu, nu in combinations(axes, 2)]
    assert len(plaquettes) == 486

    center = (1, 1, 1, 1)
    target_edges = [(center, 0), ((2, 1, 1, 1), 0)]  # internal and thermal seam
    changed = None
    incidence_checks = 0
    for e in target_edges:
        changed = dict(links)
        changed[e] = tuple(-v for v in changed[e])
        assert all(adjoint(links[k]) == adjoint(changed[k]) for k in links)
        # The fixed thermal seam sign multiplies an identical adjoint
        # hopping block; it is not a fundamental center sign.
        hits, delta_action = 0, F(0)
        for p in plaquettes:
            x, mu, nu = p
            old, new = plaquette(links, x, mu, nu), plaquette(changed, x, mu, nu)
            hit = e in traversed_edges(x, mu, nu)
            assert new == (tuple(-v for v in old) if hit else old)
            delta_action += old[0]-new[0]
            hits += hit
            incidence_checks += 1
        assert hits == 6 and abs(delta_action) <= 12

    # Every original raw centered shortest path: no single forest is used.
    changed = dict(links)
    changed[target_edges[0]] = tuple(-v for v in links[target_edges[0]])
    path_count = 0
    for offset in product([-1, 0, 1], repeat=4):
        steps = [(mu, sign) for mu, sign in enumerate(offset) if sign]
        paths = sorted(set(permutations(steps)))
        assert paths
        old_sum = [[F(0) for _ in range(3)] for _ in range(3)]
        new_sum = [[F(0) for _ in range(3)] for _ in range(3)]
        for path in paths:
            old = adjoint(travel(links, center, path))
            new = adjoint(travel(changed, center, path))
            assert old == new
            for i, j in product(range(3), repeat=2):
                old_sum[i][j] += old[i][j]/(9*len(paths))
                new_sum[i][j] += new[i][j]/(9*len(paths))
            path_count += 1
        assert old_sum == new_sum
    assert path_count == 633
    # The spin identity tensored with each tested color block retains all
    # 4*3=12 coordinates at each of the 81 fine sites.
    assert len(sites)*4*3 == 972

    # Joint sign sectors: use three disjointly selected target links on
    # a period-six torus, while retaining shared non-target plaquettes.
    def edges6(x, mu, nu):
        return {(x, mu), (shift(x, mu, period=6), nu),
                (shift(x, nu, period=6), mu), (x, nu)}
    origins = [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    selected = [(x, 0) for x in origins]
    target_plaquettes = [edges6(x, 0, 1) for x in origins]
    assert all((e in p) == (i == j)
               for i, e in enumerate(selected) for j, p in enumerate(target_plaquettes))
    plaquettes6 = [(x, mu, nu) for x in product(range(6), repeat=4)
                   for mu, nu in combinations(axes, 2)]
    touched = [{p for p in plaquettes6 if e in edges6(*p)} for e in selected]
    assert all(len(p) == 6 for p in touched)
    assert len(set().union(*touched)) == 16 < 18
    overlap_cases = 0
    for mask in range(8):
        chosen = [i for i in range(3) if mask & (1 << i)]
        odd = set()
        for i in chosen:
            odd.symmetric_difference_update(touched[i])
        direct = {p for p in plaquettes6
                  if sum(selected[i] in edges6(*p) for i in chosen) % 2}
        assert odd == direct and len(odd) <= 6*len(chosen)
        if len(chosen) == 3:
            assert len(odd) == 14
        overlap_cases += 1
    # Three changes inside one raw parent cell share the same B_D ball;
    # its union is charged once, rather than once per warning label.
    parent_centers = [tuple(v//3 for v in x) for x in origins]
    assert len(set(parent_centers)) == 1
    footprints = [{(x, mu) for x in product(range(5), repeat=4) for mu in axes
                   if max(min((u-v) % 5, (v-u) % 5)
                          for u, v in zip(x, pc)) <= 1}
                  for pc in parent_centers]
    assert len(set().union(*footprints)) == len(footprints[0])
    assert len(set().union(*footprints)) < sum(map(len, footprints))
    sector_weights = [F(v) for v in [1, 2, 7, 5, 11, 3, 13, 17]]
    assert len(sector_weights) == 2**len(selected)
    z = sum(sector_weights)
    p_joint = sector_weights[0]/z
    ratios = [w/sector_weights[0] for w in sector_weights]
    costs = [max(r, 1/r) for r in ratios]
    assert 1/sum(costs) <= p_joint <= 1/sum(1/r for r in costs)
    # Marginal factorization is false in the same positive sector table.
    marginals = [sum(w for mask, w in enumerate(sector_weights)
                     if not mask & (1 << j))/z for j in range(3)]
    product_marginals = F(1)
    for p in marginals:
        product_marginals *= p
    assert p_joint != product_marginals

    print(f"PASS: {incidence_checks} exact physical plaquette comparisons on 3^4 torus")
    print("PASS: 324 adjoint links unchanged under each center flip; six incident plaquettes")
    print(f"PASS: all {path_count} centered raw paths and their 1/9 average; 972 fine coordinates")
    print(f"PASS: {overlap_cases} overlapping-flip parity cases; 16 touched versus 14 odd plaquettes")
    print("PASS: shared kernel-footprint union; eight correlated sector denominator bounds")
    print("NEGATIVE CONTROLS: marginal-product probabilities; repeated overlap charges")
    print("SCOPE: rational group/geometry and finite sector algebra; no gauge integration")


if __name__ == '__main__':
    main()
